import OAI.Geometry.FramedLink.BraidClosure
import OAI.Geometry.FramedLink.GenericHomotopy

/-!
Disjoint smooth arcs with prescribed germs admit framings and close in a based box. Together with
homotopy invariance this gives the realization and closure laws for framed links.
-/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

open scoped unitInterval

section
variable {X : Type} [TopologicalSpace X] {x y : X} {q : PathClass x y} {a b : ℝ}

lemma RepresentsPath.sweep {K : Set ℝ} {f g : ℝ → X} {H : I × ℝ → X}
    (s : RepresentsPath (f ∘ FramedLink.interpolate a b) q)
    (ab : a ≤ b) (k : Icc a b ⊆ K)
    (ct : ContinuousOn H (univ ×ˢ K))
    (l : ∀ t ∈ K, H (0, t) = f t)
    (r : ∀ t ∈ K, H (1, t) = g t)
    (m : ∀ i, H (i, a) = f a)
    (n : ∀ i, H (i, b) = f b) :
    RepresentsPath (g ∘ FramedLink.interpolate a b) q := by
  have u := fun t => k (interpolate_mem ab t)
  have c : Continuous (fun z : I × I => H (z.1, FramedLink.interpolate a b z.2)) :=
    ct.comp_continuous (continuous_fst.prodMk ((interpolate_ct a b).comp continuous_snd))
      (fun _ => ⟨trivial, u _⟩)
  rw [show g ∘ FramedLink.interpolate a b = (fun t => H (1, FramedLink.interpolate a b t)) from
    funext fun t => (r _ (u t)).symm]
  apply RepresentsPath.homotopy c
  · convert s using 1
    exact funext fun t => l _ (u t)
  · intro i
    rw [interpolate_start, m]
    simpa only [comp_apply, interpolate_start] using s.start
  · intro i
    rw [interpolate_stop, n]
    simpa only [comp_apply, interpolate_stop] using s.stop

private lemma tails {f g : ℝ → X} (cf : Continuous f) (cg : Continuous g)
    (e : f 4 = x) (e' : g 8 = y) (q : PathClass x y) :
    ∃ h : ℝ → X, Continuous h ∧ RepresentsPath (h ∘ FramedLink.interpolate 4 8) q ∧
      (∀ t ≤ 4, h t = f t) ∧ ∀ t ≥ 8, h t = g t := by
  induction q using Path.Homotopic.Quotient.ind with
  | _ p =>
    let m t := p.extend ((t-4)/4)
    have cm : Continuous m := by unfold m; fun_prop
    have m4 : m 4 = x := by simp [m]
    have m8 : m 8 = y := by norm_num [m]
    let n (t : ℝ) := if 8 ≤ t then g t else m t
    have cn : Continuous n :=
      cg.if_le cm continuous_const continuous_id
        (by rintro _ (rfl : (8 : ℝ) = _); exact e'.trans m8.symm)
    let h t := if t ≤ 4 then f t else n t
    have ch : Continuous h :=
      cf.if_le cn continuous_id continuous_const (by
        rintro _ (rfl : _ = (4 : ℝ))
        exact e.trans (by norm_num [n,m4]))
    refine ⟨h, ch, ?_, fun _ ht => ite_eq_left ht, fun _ ht =>
      (ite_eq_right (by linarith)).trans (ite_eq_left ht)⟩
    have mm (u : ℝ) (l : 4 ≤ u) (r : u ≤ 8) : h u = m u := by
      unfold h n
      split
      · obtain rfl : u = 4 := by linarith
        exact e.trans m4.symm
      split
      · obtain rfl : u = 8 := by linarith
        exact e'.trans m8.symm
      · rfl
    convert RepresentsPath.mk p using 1
    funext t
    have k := interpolate_mem (show (4 : ℝ) ≤ 8 by norm_num) t
    rw [comp_apply, mm _ k.1 k.2]
    unfold m
    rw [show (FramedLink.interpolate 4 8 t - 4) / 4 = t by unfold FramedLink.interpolate; ring]
    simp

end

namespace BasedBox

abbrev extendedInterval : Set ℝ := Icc 1 11

abbrev leftInterval : Set ℝ := Icc 1 4

abbrev rightInterval : Set ℝ := Icc 8 11

local instance : SecondCountableTopology R.X :=
  (inferInstance : SecondCountableTopology ℝ)
local instance : T2Space R.X := (inferInstance : T2Space ℝ)

variable {M : Manifold.Collars.OrientedManifold 3} {x : M.X} (v : BasedBox M x)

lemma exists_path_with_endpoint_germs (d : DiskVec) (g : PathClass x x) :
    ∃ f : ℝ → M.X, (∀ t ∈ extendedInterval, SmoothAt R M.toOpenManifold f t) ∧
      RepresentsPath (f ∘ FramedLink.interpolate 2 10) (basepointChange (v.endpoint d 2) g
          (v.endpoint d (-2))) ∧
      (∀ t ∈ leftInterval, f t = v.box (d, t)) ∧
      ∀ t ∈ rightInterval, f t = v.box (d, t-12) := by
  have : Nonempty M.X := ⟨x⟩
  let i (t : ℝ) := v.box (d, t)
  let j (t : ℝ) := v.box (d, t-12)
  obtain ⟨h, c, s, l, r⟩ := tails
    (show Continuous i by unfold i; fun_prop)
    (show Continuous j by unfold j; fun_prop)
    (v.axis_endpoint d 4).symm
    (show j 8 = axis (v.endpoint d (-4)).chart 0 by rw [axis_endpoint]; norm_num [j])
    (basepointChange (v.endpoint d 4) g (v.endpoint d (-4)))
  have si :
      RepresentsPath (i ∘ FramedLink.interpolate 2 4) (basepointChange (v.endpoint d 2) (.refl _)
          (v.endpoint d 4)) :=
    (v.mapsPathClass_endpoint ..).representsPath (continuous_const.prodMk (interpolate_ct ..))
      (by rw [interpolate_start]) (by rw [interpolate_stop])
  have sj :
      RepresentsPath (j ∘ FramedLink.interpolate 8 10) (basepointChange (v.endpoint d (-4))
          (.refl _) (v.endpoint d (-2))) :=
    (v.mapsPathClass_endpoint ..).representsPath
      (continuous_const.prodMk (show Continuous (fun t => FramedLink.interpolate 8 10 t - 12) from (interpolate_ct ..).sub continuous_const))
      (by rw [interpolate_start]; norm_num) (by rw [interpolate_stop]; norm_num)
  have total := RepresentsPath.chain (by norm_num) (by norm_num) c.continuousOn
    (si.congr_interpolate (by norm_num) (fun t ht => (l t ht.2).symm))
    (RepresentsPath.chain (by norm_num) (by norm_num) c.continuousOn s
      (sj.congr_interpolate (by norm_num) (fun t ht => (r t ht.1).symm)))
  rw [basepointChange_trans, basepointChange_trans, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.refl_trans] at total
  have smooth (t : ℝ) (ht : t ∈ leftInterval ∪ rightInterval) :
      SmoothGermWithin R M.toOpenManifold h (leftInterval ∪ rightInterval) t := by
    have d0 := smoothAt_const (A := R) (B := Skein.TangleCategory.Euclidean 2) (x := t) d
    rcases ht with ht|ht
    · refine ⟨i, (d0.pair smoothAt_id).comp_smoothMap (v.field.localDiffeoAt _).smoothAt,
        eventually_nhdsWithin_iff.mpr ?_⟩
      filter_upwards [gt_mem_nhds (α := ℝ) (ht.2.trans_lt (show (4 : ℝ) < 8 by norm_num))]
      rintro u hu (hu'|hu')
      · exact (l u hu'.2).symm
      · exact (not_lt.mpr hu'.1 hu).elim
    · refine ⟨j, (d0.pair (smoothAt_id.sub (smoothAt_const (B := R) (12 : ℝ)))).comp_smoothMap
          (v.field.localDiffeoAt _).smoothAt,
        eventually_nhdsWithin_iff.mpr ?_⟩
      filter_upwards [lt_mem_nhds (α := ℝ) ((show (4 : ℝ) < 8 by norm_num).trans_le ht.1)]
      rintro u hu (hu'|hu')
      · exact (not_lt.mpr hu'.2 hu).elim
      · exact (r u hu'.1).symm
  have sub : leftInterval ∪ rightInterval ⊆ extendedInterval :=
    union_subset (Icc_subset_Icc le_rfl (by norm_num)) (Icc_subset_Icc (by norm_num) le_rfl)
  obtain ⟨f, sf, e, H, ch, m, n, k⟩ := smoothen (A := R) (M := M)
    (show IsClosed extendedInterval from isClosed_Icc) sub
    (show IsClosed (leftInterval ∪ rightInterval) from isClosed_Icc.union isClosed_Icc) c.continuousOn ((show IsCompact extendedInterval from isCompact_Icc).image c) smooth
  have ab : Icc 2 10 ⊆ extendedInterval := Icc_subset_Icc (by norm_num) (by norm_num)
  exact ⟨f, sf, total.sweep (by norm_num) ab ch m n
      (fun t => k t _ (.inl (by constructor <;> norm_num)))
      (fun t => k t _ (.inr (by constructor <;> norm_num))),
    fun t ht => (e (.inl ht)).trans (l t ht.2),
    fun t ht => (e (.inr ht)).trans (r t ht.1)⟩

abbrev centralInterval : Set ℝ := Icc 3 9

abbrev middle : Set ℝ := Icc 4 8

lemma middle_extendedInterval : middle ⊆ extendedInterval :=
  Icc_subset_Icc (by norm_num) (by norm_num)

private lemma miss {f : ℝ → M.X} (s : ∀ t ∈ middle, SmoothAt R M.toOpenManifold f t) :
    ∃ k ∈ cube (5/2), v.box k ∉ f '' middle := by
  have h := v.field.localDiffeoAt ((0 : DiskVec), (0 : ℝ))
  have ev : ∀ᶠ p : DiskVec in 𝓝 0,
      h.inv (v.box (p, 0)) = (p, 0) ∧
      LocalDiffeoAt M.toOpenManifold smoothBox h.inv (v.box (p, 0)) ∧
      ((p, 0) : BoxCoord) ∈ cube (5/2) :=
    ((continuous_id.prodMk continuous_const).tendsto _).eventually
      (h.left.and ((h.continuous.eventually h.localDiffeoAt_inv.near).and
        (eventually_mem_set.mpr ((cube_open _).mem_nhds
          (by constructor <;> norm_num)))))
  let j : ℝ → DiskVec := fun t => (h.inv (f t)).1
  obtain ⟨p, reg, e, b, inBox⟩ := ((haarAE_frequently
    (haarAE_regular (Skein.TangleCategory.Euclidean 2).atlas.dim R j) 0).and_eventually ev).exists
  refine ⟨(p, 0), inBox, ?_⟩
  rintro ⟨t, ht, eq⟩
  rw [← eq] at b e
  have sur := reg t (congrArg Prod.fst e) (b.smoothAt.comp (s t ht)).fst
  have le := LinearMap.finrank_le_finrank_of_surjective
    (show Surjective (derivAt R (Skein.TangleCategory.Euclidean 2) j t).toLinearMap from sur)
  rw [(Skein.TangleCategory.Euclidean 2).atlas.dim, R.atlas.dim] at le
  omega

def closedBox := v.box '' ({d : DiskVec | ‖d‖ ≤ 2} ×ˢ Icc (-2) 2)

lemma closedBox_closed : IsClosed v.closedBox :=
  have k : IsCompact {d : DiskVec | ‖d‖ ≤ 2} := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : DiskVec) 2
  ((k.prod isCompact_Icc).image v.box.continuous).isClosed

lemma field_closedBox : v.fieldSet ⊆ v.closedBox :=
  image_mono (prod_mono Subset.rfl Ioc_subset_Icc_self)

lemma off_closedBox (d : DiskVec) {t : ℝ} (h : 3 ≤ |t|) :
    v.box (d, t) ∉ v.closedBox := by
  rintro ⟨z, ⟨_, hz⟩, e⟩
  obtain rfl := v.field.inj e
  exact not_le.mpr (by norm_num : (2 : ℝ) < 3) (h.trans (abs_le.mpr hz))

private lemma exists_displacing_isotopy {f : ℝ → M.X} (s : ∀ t ∈ middle,
      SmoothAt R M.toOpenManifold f t) :
    ∃ p : CompactIsotopy M.toOpenManifold,
      (∀ t ∈ middle, p.f 1 (f t) ∉ v.closedBox) ∧
      ∀ a d t, 3 ≤ |t| → p.f a (v.box (d,t)) = v.box (d,t) := by
  have cp : IsCompact (f '' middle) :=
    isCompact_Icc.image_of_continuousOn (fun t ht => (s t ht).continuous.continuousWithinAt)
  obtain ⟨k, hk, off⟩ := v.miss s
  obtain ⟨p, w, m⟩ := exists_compressing_isotopy (show (5 : ℝ)/2 < 3 by norm_num) hk
    (v.box.continuous.continuousAt (cp.isClosed.isOpen_compl.mem_nhds off))
  obtain ⟨q, wq, e⟩ := w.through isOpen_univ (subset_univ _)
    (fun z _ => v.field.localDiffeoAt z) v.field.inj.injOn
  refine ⟨q.symm, ?_, ?_⟩
  · rintro t ht ⟨z, ⟨hz, iz⟩, eq⟩
    have a : z ∈ cube (5/2) :=
      ⟨lt_of_le_of_lt hz (by norm_num), (abs_le.mpr iz).trans_lt (by norm_num)⟩
    have b := (e 1 z trivial).symm.trans (congrArg (q.f 1) eq)
    exact m a ⟨t, ht, (b.trans ((q.f 1).apply_symm_apply _)).symm⟩
  · obtain ⟨_, sub, _, fix⟩ := wq.symm
    refine fun a d t high => fix a fun ht => ?_
    obtain ⟨z, hz, e⟩ := sub ht
    obtain rfl := v.field.inj e
    exact not_lt_of_ge high hz.2

structure SmoothArc (d : DiskVec) (g : PathClass x x) (f : ℝ → M.X) : Prop where
  smooth (t) : t ∈ extendedInterval → SmoothAt R M.toOpenManifold f t
  representsPath : RepresentsPath (f ∘ FramedLink.interpolate 2 10) (basepointChange (v.endpoint d 2) g (v.endpoint d (-2)))
  left (t) : t ∈ leftInterval → f t = v.box (d, t)
  right (t) : t ∈ rightInterval → f t = v.box (d, t-12)
  avoidsBox (t) : t ∈ centralInterval → f t ∉ v.closedBox

lemma exists_smoothArc (d : DiskVec) (g : PathClass x x) : ∃ f, v.SmoothArc d g f := by
  obtain ⟨f, s, c, l, r⟩ := v.exists_path_with_endpoint_germs d g
  obtain ⟨p, out, fix⟩ :=
    v.exists_displacing_isotopy (f := f) (fun t ht => s t (middle_extendedInterval ht))
  have sub : middle ⊆ Ioo 3 9 := fun t ht =>
    ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans_lt (by norm_num)⟩
  have di := disjoint_compl_left.mono_right sub
  obtain ⟨b, sb, _, b0, b1⟩ := bump R
    (show IsClosed (Ioo (3 : ℝ) 9)ᶜ from isOpen_Ioo.isClosed_compl)
    (show IsClosed middle from isClosed_Icc) di
  change ℝ → ℝ at b
  let j (t : ℝ) := p.f (b t) (f t)
  let H := fun z : I × ℝ => p.f (z.1.val * b z.2) (f z.2)
  have bzero (t : ℝ) (ht : t ∉ Ioo 3 9) : b t = 0 :=
    subset_of_mem_nhdsSet b0 ht
  have zl (t : ℝ) (ht : t ∈ leftInterval) : j t = v.box (d, t) := by
    unfold j
    rw [l t ht]
    by_cases ti : t ∈ Ioo 3 9
    · exact fix _ _ _ (ti.1.le.trans (le_abs_self _))
    rw [bzero _ ti, p.start]; rfl
  have high (t : ℝ) (ht : t ≤ 9) : 3 ≤ |t - 12| :=
    (show 3 ≤ -(t - 12) by linarith).trans (neg_le_abs _)
  have zr (t : ℝ) (ht : t ∈ rightInterval) : j t = v.box (d, t-12) := by
    unfold j
    rw [r t ht]
    by_cases ti : t ∈ Ioo 3 9
    · exact fix _ _ _ (high t ti.2.le)
    rw [bzero _ ti, p.start]; rfl
  refine ⟨j, fun t ht => ((sb t).pair (s t ht)).comp_smoothMap (p.smoothAt _), ?_, zl, zr, ?_⟩
  · have ct : ContinuousOn H (univ ×ˢ extendedInterval) := by
      have cb : Continuous b := continuous_iff_continuousAt.mpr fun t => (sb t).continuous
      intro z hz
      apply ContinuousAt.continuousWithinAt
      let m := fun z : I × ℝ => (z.1.val * b z.2, f z.2)
      have cm : ContinuousAt m z :=
        ((continuous_subtype_val.comp continuous_fst).continuousAt.mul
          (cb.comp continuous_snd).continuousAt).prodMk
            ((s z.2 hz.2).continuous.comp continuous_snd.continuousAt)
      exact (p.smoothAt (m z)).continuous.comp cm
    exact c.sweep (by norm_num) (Icc_subset_Icc (by norm_num) (by norm_num)) ct
      (by simp [H, p.start]) (by simp [H, j])
      (by simp [H, bzero 2 (by norm_num), p.start])
      (by simp [H, bzero 10 (by norm_num), p.start])
  · intro t ht
    by_cases a : t ≤ 4
    · rw [zl t ⟨(by norm_num : (1 : ℝ) ≤ 3).trans ht.1, a⟩]
      exact v.off_closedBox d (ht.1.trans (le_abs_self _))
    by_cases e : 8 ≤ t
    · rw [zr t ⟨e, ht.2.trans (by norm_num)⟩]
      exact v.off_closedBox d (high t ht.2)
    have k : t ∈ middle := ⟨le_of_not_ge a, le_of_not_ge e⟩
    have bt : b t = 1 := subset_of_mem_nhdsSet b1 k
    unfold j
    rw [bt]
    exact out t k

end BasedBox

end

end OAI.Geometry.FramedLink

/-! ## System of common exteriors -/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

namespace BasedBox

abbrev arcInterval : Set ℝ := Icc 2 10

abbrev openMiddle : Set ℝ := Ioo 3 9

lemma arcInterval_extendedInterval : arcInterval ⊆ extendedInterval :=
  Icc_subset_Icc (by norm_num) (by norm_num)

lemma centralInterval_arcInterval : centralInterval ⊆ arcInterval :=
  Icc_subset_Icc (by norm_num) (by norm_num)

lemma closure_openMiddle : closure openMiddle = centralInterval := closure_Ioo (by norm_num)

variable {M : Manifold.Collars.OrientedManifold 3} {x : M.X} {v : BasedBox M x} {d : DiskVec}
    {g : PathClass x x} {f : ℝ → M.X}

lemma SmoothArc.germ_outside_interval (h : v.SmoothArc d g f) (t : ℝ)
    (ht : t ∈ arcInterval \ openMiddle) :
    ∃ c ∈ ({0, 12} : Set ℝ), f =ᶠ[𝓝 t] fun y => v.box (d, y-c) := by
  by_cases a : t ≤ 3
  · refine ⟨0, by simp, ?_⟩
    have wd : leftInterval ∈ 𝓝 t :=
      Icc_mem_nhds (by linarith [ht.1.1]) (by linarith)
    filter_upwards [wd] with y hy
    rw [sub_zero]
    exact h.left y hy
  refine ⟨12, by simp, ?_⟩
  have b : 9 ≤ t := le_of_not_gt fun k => ht.2 ⟨lt_of_not_ge a, k⟩
  have wd : rightInterval ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith [ht.1.2])
  filter_upwards [wd] with y hy using h.right y hy

def translatedTube (v : BasedBox M x) (d : DiskVec) (c : ℝ) : NormalChart ℝ M :=
  v.strandChart (fun _ => d) ∘ (· - c)

lemma tube_translatedTube {t c : ℝ} (e : f =ᶠ[𝓝 t] fun y => v.box (d, y-c)) :
    Tube (productOrientation line) M.orientation f (uncurry (v.translatedTube d c)) t := by
  have pos :
      Manifold.Orientation.PreservesOrientation line.orientation line.orientation
        (fun y : ℝ => y - c) :=
    Manifold.Orientation.positive_real (by fun_prop) (by simp)
  constructor
  · exact (orientedAt_comp (pos.pointwise t)).mp (v.orientedAt contDiff_const _)
  · filter_upwards [e] with y hy
    exact (v.axis_strandChart _ _).trans hy.symm

lemma SmoothArc.injective_off_middle (h : v.SmoothArc d g f)
    {d' g' f'} (h' : v.SmoothArc d' g' f')
    {t u : ℝ} (ht : t ∈ arcInterval \ openMiddle) (hu : u ∈ arcInterval \ openMiddle)
    (eq : f t = f' u) : d = d' ∧ t = u := by
  obtain ⟨c, hc, a⟩ := h.germ_outside_interval _ ht
  obtain ⟨c', hc', b⟩ := h'.germ_outside_interval _ hu
  rw [a.self_of_nhds, b.self_of_nhds] at eq
  obtain ⟨ed, e⟩ := Prod.mk.inj (v.field.inj eq)
  refine ⟨ed, ?_⟩
  rcases hc with rfl|rfl <;> rcases hc' with rfl|rfl <;>
    linarith [ht.1.1, ht.1.2, hu.1.1, hu.1.2]

structure ImmersedArc (v : BasedBox M x) (d : DiskVec) (g : PathClass x x) (f : ℝ → M.X) :
    Prop where
  imm (t) : t ∈ arcInterval → ImmersionAt R M.toOpenManifold f t
  representsPath : RepresentsPath (f ∘ FramedLink.interpolate 2 10) (basepointChange (v.endpoint d 2) g (v.endpoint d (-2)))
  left : f =ᶠ[𝓝 2] fun y => v.box (d, y-0)
  right : f =ᶠ[𝓝 10] fun y => v.box (d, y-12)
  away (t) : t ∈ Ioc 2 10 → f t ∉ v.fieldSet

lemma SmoothArc.off {t} (h : v.SmoothArc d g f) (ht : t ∈ Ioc 2 10)
    (k : t ∉ openMiddle) : f t ∉ v.fieldSet := by
  obtain ⟨c, hc, e⟩ := h.germ_outside_interval _ ⟨Ioc_subset_Icc_self ht, k⟩
  rintro ⟨z, hz, u⟩
  obtain rfl := v.field.inj (u.trans e.self_of_nhds)
  have m : t-c ∈ Ioc (-2) 2 := hz.2
  rcases hc with rfl|rfl <;> linarith [ht.1,ht.2,m.1,m.2]

open scoped unitInterval in
lemma SmoothArc.immersedArc_of_homotopy (h : v.SmoothArc d g f)
    {j : ℝ → M.X} {H : I × ℝ → M.X}
    (imm : ∀ t ∈ arcInterval, ImmersionAt R M.toOpenManifold j t)
    (aloof : MapsTo j centralInterval v.closedBoxᶜ)
    (ct : ContinuousOn H (univ ×ˢ arcInterval))
    (l : ∀ t, H (0, t) = f t) (r : ∀ t, H (1, t) = j t)
    (stay : ∀ z t, t ∉ openMiddle → H (z, t) = f t) :
    v.ImmersedArc d g j := by
  have eq (t) (k : t ∉ openMiddle) : j t = f t := (r t).symm.trans (stay 1 t k)
  refine ⟨imm, h.representsPath.sweep (by norm_num) Subset.rfl ct
    (fun t _ => l t) (fun t _ => r t)
    (fun z => stay z 2 (by norm_num [openMiddle]))
    (fun z => stay z 10 (by norm_num [openMiddle])),?_,?_,?_⟩
  · filter_upwards [show Icc 1 3 ∈ 𝓝 (2 : ℝ) from Icc_mem_nhds (by norm_num) (by norm_num)]
      with y hy
    rw [eq y (fun k => not_lt.mpr hy.2 k.1), sub_zero]
    exact h.left y ⟨hy.1, hy.2.trans (by norm_num)⟩
  · filter_upwards [show Icc 9 11 ∈ 𝓝 (10 : ℝ) from Icc_mem_nhds (by norm_num) (by norm_num)]
      with y hy
    rw [eq y (fun k => not_lt.mpr hy.1 k.2)]
    exact h.right y ⟨le_trans (by norm_num) hy.1, hy.2⟩
  · intro t ht
    by_cases k : t ∈ openMiddle
    · exact fun mem => aloof (Ioo_subset_Icc_self k) (v.field_closedBox mem)
    rw [eq t k]
    exact h.off ht k

variable {ι : Type} {feet : ι → DiskVec}

lemma exists_disjoint_immersions [Finite ι] (v : BasedBox M x)
    (feet_inj : Injective feet) (rates : ι → PathClass x x) :
    ∃ j : ι → ℝ → M.X, (∀ i, v.ImmersedArc (feet i) (rates i) (j i)) ∧
      InjOn (uncurry j) (univ ×ˢ arcInterval) := by
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  choose f h using fun i => v.exists_smoothArc (feet i) (rates i)
  let A := copies ι line
  let K : Set (ι × ℝ) := univ ×ˢ arcInterval
  let s : Set (ι × ℝ) := univ ×ˢ openMiddle
  have enter (i : ι) (t : ℝ) : LocalDiffeoAt R A.toOpenManifold (Prod.mk i) t :=
    ((copies_enter line i).pointwise t).regular
  have skyly {z} (hz : z ∈ K \ s) : z.2 ∈ arcInterval \ openMiddle :=
    ⟨hz.1.2, fun k => hz.2 ⟨trivial, k⟩⟩
  have cl : closure s = univ ×ˢ centralInterval := by
    unfold s
    rw [closure_prod_eq, closure_univ, closure_openMiddle]
  have sm (z) (hz : z ∈ K) : SmoothAt A.toOpenManifold M.toOpenManifold (uncurry f) z :=
    smooth_factor (enter z.1 z.2) ((h z.1).smooth z.2 (arcInterval_extendedInterval hz.2))
  have im (z) (hz : z ∈ K \ s) : ImmersionAt A.toOpenManifold M.toOpenManifold (uncurry f) z := by
    obtain ⟨_, _, e⟩ := (h z.1).germ_outside_interval z.2 (skyly hz)
    refine ImmersionAt.of_localDiffeoAt_comp ?_ (enter z.1 z.2)
    exact (tube_translatedTube e).immersionAt
  have inj : InjOn (uncurry f) (K \ s) := by
    intro z hz y hy eq
    obtain ⟨a, b⟩ := (h z.1).injective_off_middle (h y.1) (skyly hz) (skyly hy) eq
    exact Prod.ext (feet_inj a) b
  obtain ⟨j, H, ji, jm, into, c, l, r, stay⟩ := exists_supported_homotopy (copies_coveredByCharts ι)
    (show IsCompact K from isCompact_univ.prod isCompact_Icc)
    (show IsOpen s from isOpen_univ.prod isOpen_Ioo)
    (cl.symm ▸ prod_mono Subset.rfl centralInterval_arcInterval) (uncurry f) sm im inj
    v.closedBox_closed.isOpen_compl
    (fun z hz => (h z.1).avoidsBox z.2 (show z ∈ univ ×ˢ centralInterval from cl ▸ hz).2)
  refine ⟨curry j, fun i => ?_, ji⟩
  apply (h i).immersedArc_of_homotopy
    (fun t ht => (jm (i, t) ⟨trivial, ht⟩).comp (enter i t).immersionAt)
    (fun t ht => into (show (i, t) ∈ closure s from cl.symm ▸ ⟨trivial, ht⟩))
    (c.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      (fun z hz => ⟨trivial, trivial, hz.2⟩))
    (fun t => l (i, t)) (fun t => r (i, t))
    (fun z t ht => stay z (i, t) (fun hk => ht hk.2))

private lemma extend {s : Set ℝ} (c : IsClosed s) (sub : s ⊆ arcInterval)
    (i : ∀ t ∈ arcInterval, ImmersionAt R M.toOpenManifold f t)
    (K : NormalChart ℝ M)
    (k : ∀ t ∈ s, Tube (productOrientation line) M.orientation f (uncurry K) t) :
    ∃ H : NormalChart ℝ M,
      (∀ t ∈ arcInterval, Tube (productOrientation line) M.orientation f (uncurry H) t) ∧
      ∀ t ∈ s, H =ᶠ[𝓝 t] K := by
  classical
  let : SecondCountableTopology line.X := line.secondCountable
  let : T2Space line.X := line.hausdorff
  obtain ⟨r, h, e⟩ := tube_extend (A := line.toOpenManifold) (productOrientation line) M.orientation
    (show IsCompact arcInterval from isCompact_Icc) i c sub k
  have n : {t : ℝ | uncurry K =ᶠ[𝓝 (t,0)] r} ∈ 𝓝ˢ s :=
    mem_nhdsSet_iff_forall.mpr fun t ht =>
      ((continuous_id.prodMk continuous_const).tendsto t).eventually
        (eventually_eventually_nhds.mpr (e t ht))
  obtain ⟨z, nz, cz, ez⟩ := exists_mem_nhdsSet_isClosed_subset n c
  let H (t : ℝ) := if t ∈ z then K t else curry r t
  refine ⟨H, fun t ht => (h t ht).congr ?_, fun t ht =>
    eventually_of_mem ((nhds_le_nhdsSet ht) nz) (fun _ h => ite_eq_left h)⟩
  by_cases tz : t ∈ z
  · have a : uncurry K =ᶠ[𝓝 (t, 0)] r := ez tz
    filter_upwards [a] with p ep
    dsimp only [uncurry, H]
    split
    · exact ep.symm
    exact rfl
  · filter_upwards [continuous_fst.continuousAt (cz.isOpen_compl.mem_nhds tz)] with p hp
    dsimp only [uncurry, H]
    rw [ite_eq_right hp]
    rfl

lemma ImmersedArc.exists_framing (j : v.ImmersedArc d g f) (inj : InjOn f arcInterval) :
    ∃ F : NormalChart ℝ M, EqOn (axis F) f arcInterval ∧
      FramedArc (v.endpoint d 2) g (v.endpoint d (-2)) (arcRange 2 10 F)
        (standardAlong 2 10 F) 2 10 F := by
  let K (t : ℝ) := if t < 6 then v.translatedTube d 0 t else v.translatedTube d 12 t
  have kl : K =ᶠ[𝓝 2] v.translatedTube d 0 :=
    eventually_of_mem (gt_mem_nhds (by norm_num : (2 : ℝ) < 6)) (fun _ h => ite_eq_left h)
  have kr : K =ᶠ[𝓝 10] v.translatedTube d 12 :=
    eventually_of_mem (lt_mem_nhds (by norm_num : (6 : ℝ) < 10))
      (fun _ h => ite_eq_right (not_lt_of_ge h.le))
  have ends : ({2,10} : Set ℝ) ⊆ arcInterval := by rintro _ (rfl|rfl) <;> norm_num [arcInterval]
  obtain ⟨F, all, e⟩ := extend ((finite_singleton _).insert _).isClosed ends j.imm K (by
    rintro _ (rfl|rfl)
    · exact (tube_translatedTube j.left).congr (normalChart_germ (A := line) kl.symm)
    · exact (tube_translatedTube j.right).congr (normalChart_germ (A := line) kr.symm))
  have u : EqOn (axis F) f arcInterval := fun t ht => (all t ht).val
  have inj' : InjOn (axis F) (Ioc 2 10) :=
    (inj.congr u.symm).mono Ioc_subset_Icc_self
  refine ⟨F,u,by norm_num,fun t ht => (all t ht).positive,?_,?_,
    j.representsPath.congr_interpolate (by norm_num) u.symm,inj'.bijOn_image,fun _ => id⟩
  · filter_upwards [(e 2 (by simp)).trans kl] with t ht
    rw [ht, endpoint_foot, translatedTube, comp_apply]
    congr 1
    ring
  · filter_upwards [(e 10 (by simp)).trans kr] with t ht
    rw [ht, endpoint_foot, translatedTube, comp_apply]
    congr 1
    ring

lemma disjointArcs [Finite ι] (v : BasedBox M x) (inj : Injective feet)
    (rates : ι → PathClass x x) :
    ∃ F, v.DisjointArcs feet rates F := by
  obtain ⟨f, j, a⟩ := v.exists_disjoint_immersions inj rates
  have each (i) : InjOn (f i) arcInterval :=
    fun t ht u hu e => congrArg Prod.snd
      (a (x₁ := (i, t)) (x₂ := (i, u)) ⟨trivial, ht⟩ ⟨trivial, hu⟩ e)
  choose F z step using fun i => (j i).exists_framing (each i)
  refine ⟨F, step, ?_, ?_⟩
  · intro i k n
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, e⟩
    have x := Ioc_subset_Icc_self ht
    have y := Ioc_subset_Icc_self hu
    rw [z k y, z i x] at e
    exact n (congrArg Prod.fst (show (i, t) = (k, u) from
      a ⟨trivial, x⟩ ⟨trivial, y⟩ e.symm))
  · refine fun i => disjoint_left.mpr ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [z i (Ioc_subset_Icc_self ht)]
    exact (j i).away t ht

end BasedBox

private lemma atPoint {n : ℕ} (A B : OpenManifold n) (a : A.X) (b : B.X) :
    ∃ f, LocalDiffeoAt A B f a ∧ f a = b := by
  obtain ⟨c, e⟩ : ∃ c : PartialDiffeo A (Skein.TangleCategory.Euclidean n), a ∈ c.source :=
    A.atlas.exists_euclidean_chart _
  obtain ⟨d, h⟩ : ∃ d : PartialDiffeo B (Skein.TangleCategory.Euclidean n), b ∈ d.source :=
    B.atlas.exists_euclidean_chart _
  let v : Skein.Euclidean n := d b - c a
  let t (z : Skein.Euclidean n) := z + v
  have ta : t (c a) = d b := add_sub_cancel _ _
  have hereT :
      LocalDiffeoAt (Skein.TangleCategory.Euclidean n) (Skein.TangleCategory.Euclidean n) t
        (c a) := by
    have i := smoothAt_id (A := Skein.TangleCategory.Euclidean n) (x := c a)
    have k :=
      smoothAt_const (A := Skein.TangleCategory.Euclidean n) (B := Skein.TangleCategory.Euclidean n)
        (x := c a) v
    apply (i.add k).localDiffeoAt
    erw [i.d_add k, d_id, d_const, add_zero]
    exact bijective_id
  have dhi := localDiffeoAt_partialDiffeo d h
  have r : LocalDiffeoAt (Skein.TangleCategory.Euclidean n) B dhi.inv (t (c a)) :=
    ta.symm ▸ dhi.localDiffeoAt_inv
  exact ⟨_, (r.comp hereT).comp (localDiffeoAt_partialDiffeo c e),
      (congrArg dhi.inv ta).trans dhi.at_inv⟩

variable (M : Manifold.Collars.OrientedManifold 3)

private lemma exists_local_chart {s : Set (ℝ × ℝ × ℝ)} (h : s ∈ 𝓝 0) :
    ∃ f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, (∀ z, LocalDiffeoAt triple triple f z) ∧
      Injective f ∧ f 0 = 0 ∧ ∀ z, f z ∈ s := by
  change s ∈ 𝓝 (0, 0, 0) at h
  rw [nhds_prod_eq, nhds_prod_eq] at h
  obtain ⟨u, hu, t, ht, k⟩ := mem_prod_iff.mp h
  obtain ⟨v, hv, w, hw, l⟩ := mem_prod_iff.mp ht
  obtain ⟨a, pa, ia, za, ma⟩ := exists_interval_chart hu
  obtain ⟨b, pb, ib, zb, mb⟩ := exists_interval_chart hv
  obtain ⟨c, pc, ic, zc, mc⟩ := exists_interval_chart hw
  exact ⟨Prod.map a (Prod.map b c),
    fun z => LocalDiffeoAt.prod (pa.regular _) (LocalDiffeoAt.prod (pb.regular _) (pc.regular _)),
    ia.prodMap (ib.prodMap ic), Prod.ext za (Prod.ext zb zc),
    fun z => k ⟨ma _, l ⟨mb _, mc _⟩⟩⟩

lemma orientedBox (x : M.X) : ∃ f : BoxCoord → M.X, OrientedBox M f ∧ f 0 = x := by
  obtain ⟨c, h, z⟩ := atPoint triple M.toOpenManifold ((0 : ℝ), (0 : ℝ), (0 : ℝ)) x
  obtain ⟨u, nu, i⟩ := h.inj
  obtain ⟨j, jh, ji, jz, jm⟩ := exists_local_chart (inter_mem nu h.near)
  have here (t) : LocalDiffeoAt triple M.toOpenManifold (c ∘ j) t :=
    LocalDiffeoAt.comp (jm t).2 (jh t)
  have inj : Injective (c ∘ j) :=
    fun a b e => ji (i (jm a).1 (jm b).1 e)
  have cz : (c ∘ j) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = x :=
    (congrArg c jz).trans z
  obtain ⟨o, p, flick⟩ := standardCrossing.toCrossing_orient
  have f0 : standardCrossing.toCrossing 0 = (0,0,0) := by simp [CrossingModel.toCrossing,CrossingModel.horizontal]
  rcases Manifold.Orientation.positive_either o M.orientation here
      (inferInstance : PreconnectedSpace (ℝ × ℝ × ℝ)) with q | q
  · exact ⟨_, ⟨p.comp q, inj.comp standardCrossing.ofCrossing_toCrossing.injective⟩,
      (congrArg (c ∘ j) f0).trans cz⟩
  · have fz : CrossingModel.reflect (standardCrossing.toCrossing 0) = (0,0,0) := by rw [f0]; simp [CrossingModel.reflect]
    exact ⟨_, ⟨(p.comp flick).comp q.negL,
      inj.comp (CrossingModel.reflect_reflect.injective.comp standardCrossing.ofCrossing_toCrossing.injective)⟩,
      (congrArg (c ∘ j) fz).trans cz⟩

lemma basedBox_exists {U : Set M.X} (o : IsOpen U) (d : Dense U) (x : M.X) :
    ∃ v : BasedBox M x, OrientedBoxIn M U 2 v.box := by
  obtain ⟨f, h, z⟩ := orientedBox M x
  obtain ⟨p, k⟩ := lift_through o d (h.studio (by norm_num : (1 : ℝ) < 3))
    (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have u : OrientedBox M (p.f 1 ∘ f) :=
    ⟨h.pos.comp (isotopyPlacement M p 1).preservesOrientation, (p.f 1).injective.comp h.inj⟩
  have ct := continuous_iff_continuousAt.mpr fun t => (u.localDiffeoAt t).continuous
  let e : Path x (p.f 1 (f 0)) := {
    toFun := fun t => p.f t (f 0)
    continuous_toFun := (continuous_iff_continuousAt.mpr
      (fun z => (p.smoothAt z).continuous)).comp (continuous_subtype_val.prodMk continuous_const)
    source' := (congrFun p.start (f 0)).trans z
    target' := rfl
  }
  exact ⟨⟨⟨_, ct⟩, u, .mk e⟩, k⟩

theorem linkClassification : LinkClassification where
  realize d := exists_framed_representative d
  invariant o d t := t.invariant o d
  close := by
    intro M U ι κ _ _ ne x g feet σ k l o d h c
    obtain ⟨a⟩ := ne
    obtain ⟨v, s⟩ := basedBox_exists M o d x
    obtain ⟨F, w⟩ := v.disjointArcs (h a).feet_inj g
    obtain ⟨z, b, e, t⟩ := w.close h c
    exact ⟨2, v.box, z, s, b, e, t⟩

end

end OAI.Geometry.FramedLink
