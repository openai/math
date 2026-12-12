import OAI.Geometry.ExoticSphere.PageCuts.RibbonPlacements
import OAI.Geometry.ExoticSphere.PageCuts.SlitCoordinates
import OAI.Geometry.ExoticSphere.PageCuts.SlitDeformation

/-!
Coordinates on the target page are affine across the cutting windows and identify the induced seam.
-/

/-! ## Target page slit coordinates -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

open scoped ContDiff

lemma frame_Ioo {s : Set ℝ} (c : IsConnected s) (o : IsOpen s)
    (l : BddBelow s) (u : BddAbove s) :
    ∃ a b, a < b ∧ s = Ioo a b :=
  have e : s = Ioo (sInf s) (sSup s) := Subset.antisymm
    (by simpa only [o.interior_eq, interior_Icc] using
      interior_mono (subset_Icc_csInf_csSup l u))
    (c.Ioo_csInf_csSup_subset l u)
  ⟨_, _, nonempty_Ioo.mp (e ▸ c.nonempty), e⟩

private structure CollarReparametrization extends IncreasingEmbedding where
  range_eq : range fn = extendedInterval
  inner {x} : |x| ≤ 1 → fn x = x

private lemma collarReparametrization : Nonempty CollarReparametrization := by
  obtain ⟨j, h, t⟩ := IncreasingEmbedding.squeeze (a := -2) (b := -1) (c := 1) (d := 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a, b, _, r⟩ := frame_Ioo (isConnected_range j.continuous)
    j.oriented.regular.isOpenMap.isOpen_range ⟨-2, by rintro _ ⟨x, rfl⟩; exact (t x).1.le⟩
    ⟨2, by rintro _ ⟨x, rfl⟩; exact (t x).2.le⟩
  have inside {x} (e : |x| ≤ 1) : x ∈ Ioo a b :=
    r ▸ (show x ∈ range j from ⟨_, h (abs_le.mp e)⟩)
  have l := (inside (x := -1) (by norm_num)).1
  have u := (inside (x := 1) (by norm_num)).2
  obtain ⟨p, pa, px⟩ := (Manifold.Collars.IncreasingDiffeo.translate (-2-a)).splice' .refl l
    (show a + (-2-a) < -1 by linarith)
  change ∀ x, _ → p x = x at px
  obtain ⟨q, qx, qb⟩ := p.splice' (.translate (2-b)) u
    (by rw [px 1 (by norm_num)]; change 1 < b + (2-b); linarith)
  have qa : q a = -2 := by
    rw [qx a (by linarith), pa a le_rfl]; unfold Manifold.Collars.IncreasingDiffeo.translate; dsimp only; ring
  have qb' : q b = 2 := by
    rw [qb b le_rfl]; unfold Manifold.Collars.IncreasingDiffeo.translate; dsimp only; ring

  refine ⟨j.trans (.ofProfile q), ?_, ?_⟩
  · change range (q ∘ j) = _
    rw [range_comp, r]
    ext y
    obtain ⟨x, rfl⟩ := q.onto y
    rw [mem_image_iff_of_inverse q.left q.right, q.left]
    exact (q.maps_Ioo qa qb' x).symm
  · intro x e
    have w := abs_le.mp e
    change q (j x) = x
    rw [h w, id, qx x w.2, px x w.1]

private def cutW := collarReparametrization.some

private lemma cut_mem (x) : cutW.fn x ∈ extendedInterval :=
  cutW.range_eq ▸ mem_range_self _

private lemma cut_small {x} (h : |cutW.fn x| ≤ 1) :
    cutW.fn x = x :=
  cutW.strict.injective (cutW.inner h)

private lemma lateral {k} (pos : 0 < k) :
    ∃ (j : IncreasingEmbedding) (s : ℝ), 0 < s ∧ range j.fn = Band ∧
      ∀ a, |a| ≤ k → j a = s*a := by
  let p := Manifold.Collars.IncreasingDiffeo.affine k⁻¹ 0 (inv_pos.mpr pos)
  let q := Manifold.Collars.IncreasingDiffeo.affine (1/2) 0 (by norm_num)
  refine ⟨(IncreasingEmbedding.ofProfile p).trans (cutW.toIncreasingEmbedding.trans (.ofProfile q)),
    (1/2)*k⁻¹,by positivity,?_,?_⟩
  · change range (q ∘ cutW.fn ∘ p) = _
    rw [range_comp, p.onto.range_comp, cutW.range_eq]
    ext y
    obtain ⟨x, rfl⟩ := q.onto y
    rw [mem_image_iff_of_inverse q.left q.right, q.left]
    exact (q.maps_Ioo (by norm_num [q, Manifold.Collars.IncreasingDiffeo.affine])
        (by norm_num [q, Manifold.Collars.IncreasingDiffeo.affine]) x).symm

  · intro a h
    have bound : |p a| ≤ 1 := by
      change |k⁻¹*a+0| ≤ 1
      rw [add_zero, abs_mul, abs_inv, abs_of_pos pos, inv_mul_le_iff₀ pos, mul_one]
      exact h
    change q (cutW.fn (p a)) = _
    rw [cutW.inner bound]
    change 1/2 * (k⁻¹*a+0)+0 = _
    ring

variable {n : ℕ} {ι : Type} {C : BeltSystem n ι}

structure SeamCoordinates (T : C.SeamWidth) where
  side : IncreasingEmbedding
  range_eq : range side.fn = Band
  scale : ℝ
  pos : 0 < scale
  side_at (x : C.Track) {a} : a ∈ C.window x → side a = scale*a
  length : ℝ → ℝ
  smooth (a) : SmoothAt R R length a
  size (a) : length a ∈ Icc 0 T.width
  zero (a) : a ∈ PageCuts.punctures n ↔ length a = 0
  length_at (x : C.Track) {a} : a ∈ C.window x → length a = T.width

lemma seamCoordinates [Finite ι] (T : C.SeamWidth) : Nonempty (SeamCoordinates T) := by
  let K := ⋃ x, C.window x
  have c : IsCompact K := isCompact_iUnion fun _ => isCompact_Icc
  obtain ⟨s, hs⟩ := (c.image continuous_abs).bddAbove
  obtain ⟨j, l, p, r, t⟩ := lateral (show 0 < max 1 s by positivity)
  have d : Disjoint (PageCuts.punctures n) K := disjoint_left.mpr fun a e m =>
    let ⟨x, m⟩ := mem_iUnion.mp m
    (C.window_sub x m).1 e
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)
  have : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  obtain ⟨f, g, h, z, w⟩ := exists_smooth_separator R (punctures_finite n).isClosed c.isClosed d
  refine ⟨j, r, l, p, fun x a m => t _ ((hs (mem_image_of_mem _ (mem_iUnion.mpr ⟨x, m⟩))).trans
    (le_max_right ..)), fun a => T.width * f a,
    fun a => (smoothAt_const (B := R) _).mul (g a), ?_, ?_, ?_⟩
  · intro a; exact ⟨mul_nonneg T.pos.le (h a).1,
      mul_le_of_le_one_right T.pos.le (h a).2⟩
  · intro a; rw [mul_eq_zero, or_iff_right T.pos.ne']
    exact z a
  · intro x a m
    rw [(w a).mp (mem_iUnion.mpr ⟨x, m⟩), mul_one]

namespace SeamCoordinates
open SlitCoordinates

variable {T : C.SeamWidth} (g : SeamCoordinates T)

private def heightMap (a w : ℝ) :=
  g.length a * w + β w - β (-w)

private lemma heightMap_inner (a) {w} (h : |w| ≤ 1) :
    g.heightMap a w = g.length a * w := by
  rw [heightMap, β_start (abs_le.mp h).2, β_start (neg_le.mp (abs_le.mp h).1), add_zero, sub_zero]

private lemma heightMap_smooth (a) : ContDiff ℝ ∞ (g.heightMap a) := by
  have := β_smooth
  unfold heightMap
  fun_prop

private lemma heightMap_mono (a) : Monotone (g.heightMap a) := fun _ _ h =>
  sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left h (g.size a).1)
    (β_mono h)) (β_mono (neg_le_neg h))

private lemma heightMap_deriv {a w} (h : a ∉ PageCuts.punctures n ∨ 1 < |w|) :
    0 < deriv (g.heightMap a) w := by
  have f x := (β_smooth.differentiable (by simp) x).hasDerivAt
  have k := (((hasDerivAt_id' w).const_mul (g.length a)).add (f w)).sub
    ((f (-w)).comp w (hasDerivAt_id' w).neg)
  erw [k.deriv]
  have u : 0 ≤ deriv β w := β_mono.deriv_nonneg
  have v : 0 ≤ deriv β (-w) := β_mono.deriv_nonneg
  have s := (g.size a).1
  rcases h with h|h
  · have := lt_of_le_of_ne' s ((g.zero a).not.mp h)
    linarith
  · rcases lt_abs.mp h with h|h
    · linarith [β_deriv h]
    · linarith [β_deriv h]

private lemma heightMap_unique {a w v} (h : a ∉ PageCuts.punctures n ∨ 1 < |w|)
    (e : g.heightMap a w = g.heightMap a v) : w = v := by
  have s := g.heightMap_deriv h
  rcases lt_trichotomy w v with k|k|k
  · have m : IsLocalMax (g.heightMap a) w :=
      (eventually_lt_nhds k).mono fun _ i =>
        (g.heightMap_mono a i.le).trans_eq e.symm
    exact (s.ne' m.deriv_eq_zero).elim
  · exact k
  · have m : IsLocalMin (g.heightMap a) w :=
      (eventually_gt_nhds k).mono fun _ i =>
        e.trans_le (g.heightMap_mono a i.le)
    exact (s.ne' m.deriv_eq_zero).elim

private lemma heightMap_large (a) {w} (h : 2 ≤ w) : w-1 ≤ g.heightMap a w := by
  rw [heightMap, β_start (show -w ≤ 1 by linarith), β,
    Real.smoothTransition.one_of_one_le (by linarith), mul_one, sub_zero]
  exact le_add_of_nonneg_left (mul_nonneg (g.size a).1 (by linarith))

private lemma heightMap_odd (a w) : g.heightMap a (-w) = -g.heightMap a w := by
  unfold heightMap; rw [neg_neg]; ring

private lemma heightMap_onto (a) : Surjective (g.heightMap a) := by
  intro b
  let k := |b| + 2
  have s := g.heightMap_large a (w := k) (by unfold k; linarith [abs_nonneg b])
  unfold k at s
  obtain ⟨w, _, e⟩ := intermediate_value_Icc (show -k ≤ k by unfold k; grind)
    (g.heightMap_smooth a).continuous.continuousOn

    (show b ∈ Icc _ _ by rw [heightMap_odd]; unfold k; grind)
  exact ⟨w, e⟩

private def flatten (z : ℝ × ℝ) : ℂ := ⟨z.1, -g.heightMap z.1 z.2⟩

private abbrev slitPlane (n : ℕ) :=
  {z : ℝ × ℝ | z.1 ∉ PageCuts.punctures n ∨ 1 < |z.2|}

private lemma slitPlane_open : IsOpen (slitPlane n) :=
  ((punctures_finite n).isClosed.isOpen_compl.preimage continuous_fst).union
    (isOpen_lt continuous_const continuous_snd.abs)

private lemma on_page (z : ℝ × ℝ) :
    g.flatten z ∈ puncturedPlane n ↔ z ∈ slitPlane n := by
  have h :
      g.flatten z ∈ Pages.PlanarCurves.punctures n ↔ z.1 ∈ PageCuts.punctures n ∧
        g.heightMap z.1 z.2 = 0 := by
    constructor
    · rintro ⟨i, e⟩
      have k : g.heightMap z.1 z.2 = 0 := by simpa [flatten] using congrArg Complex.im e.symm
      exact ⟨⟨i, by rw [e, flatten, k, neg_zero]; rfl⟩, k⟩
    · rintro ⟨m, k⟩; rw [flatten, k, neg_zero]; exact m
  change (_ ∉ Pages.PlanarCurves.punctures n) ↔ (_ ∨ _)
  rw [h]
  by_cases m : z.1 ∈ PageCuts.punctures n
  · simp only [m, true_and, not_true_eq_false, false_or]
    have F {x} (q : |x| ≤ 1) : g.heightMap z.1 x = 0 := by
      rw [heightMap_inner g _ q, (g.zero _).mp m, zero_mul]

    refine ⟨fun e => lt_of_not_ge fun q => e (F q), fun t e => ?_⟩
    have := g.heightMap_unique (.inr t) (e.trans (F (x := 0) (by norm_num)).symm)
    rw [this] at t; norm_num at t
  · simp [m]

private lemma flatten_bij : BijOn g.flatten (slitPlane n) (puncturedPlane n) := by
  refine ⟨fun _ => (g.on_page _).mpr, ?_, ?_⟩
  · rintro ⟨a, w⟩ h ⟨b, v⟩ _ e
    obtain ⟨r, t⟩ := Complex.mk.inj e
    dsimp only at r; subst b
    exact Prod.ext rfl (g.heightMap_unique h (neg_inj.mp t))
  · rintro ⟨a, b⟩ h
    obtain ⟨w, q⟩ := g.heightMap_onto a (-b)
    have e : g.flatten (a, w) = ⟨a, b⟩ := Complex.ext rfl (neg_eq_iff_eq_neg.mpr q)
    exact ⟨_, (g.on_page _).mp (by rw [e]; exact h), e⟩

private lemma flatten_pos {z} (h : z ∈ slitPlane n) :
    Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst
        Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
      Manifold.Orientation.complexOrientation g.flatten z := by
  have f : SmoothAt (R.prod R) R (fun z => g.heightMap z.1 z.2) z :=
    (((g.smooth _).comp smoothAt_fst).mul smoothAt_snd).add
      (smoothAt_snd.post β β_smooth _) |>.sub
        (smoothAt_snd.post (fun t => β (-t)) (β_smooth.comp contDiff_id.neg) _)
  have step :=
    Manifold.Orientation.positiveAt_skew_right f
      ((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.realOrientation).pointwise _)
    (Manifold.Orientation.positiveAt_real (Eventually.of_forall fun _ => (g.heightMap_smooth _).contDiffAt)
      (g.heightMap_deriv h))

  have neg :=
    (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation).prod
      IncreasingEmbedding.neg_negmap
  rw [Manifold.Orientation.rightFirst_neg_right] at neg
  exact step.comp ((neg.comp Manifold.Orientation.positive_complex).pointwise _)

private def inverseFlatten := invFunOn g.flatten (slitPlane n)

private def unflattenAt (x : (page n).X) := g.inverseFlatten x.val

private lemma inverse_mem (x) :
    g.unflattenAt x ∈ slitPlane n ∧ g.flatten (g.unflattenAt x) = x.val :=
  have w := g.flatten_bij.invOn_invFunOn
  ⟨(g.flatten_bij.symm w.symm).mapsTo x.property, w.2 x.property⟩

private lemma unflattenAt_pos :
    Manifold.Orientation.PreservesOrientation (page n).orientation
      (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation) g.unflattenAt := by
  apply Manifold.Orientation.positive_of; intro x
  refine ((positive_val n).pointwise x).comp (w := Manifold.Orientation.rightFirst
      Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
    (g := g.inverseFlatten) ?_
  obtain ⟨z, m, e⟩ := g.flatten_bij.surjOn x.property
  rw [← e]
  apply (g.flatten_pos m).of_comp_right
  exact ((Manifold.Orientation.PreservesOrientation.identity _).pointwise _).germ
    ((slitPlane_open.eventually_mem m).mono
    (fun _ q => (g.flatten_bij.invOn_invFunOn.1 q).symm))

def transverseCoord (x : (page n).X) : ℝ := cutW.fn (g.unflattenAt x).2

def chart (x : (page n).X) : ℝ × ℝ := (g.side x.val.re, g.transverseCoord x)

lemma transverseCoord_bound (x) : g.transverseCoord x ∈ extendedInterval := cut_mem _

lemma side_bound (a) : g.side a ∈ Band :=
  g.range_eq ▸ mem_range_self _

private lemma east (x) : (g.unflattenAt x).1 = x.val.re :=
  congrArg Complex.re (g.inverse_mem x).2

private lemma chart_eq :
    g.chart = Prod.map g.side cutW.fn ∘ g.unflattenAt :=
  funext fun x => Prod.ext (congrArg g.side (g.east x).symm) rfl

lemma chart_positive :
    Manifold.Orientation.PreservesOrientation (page n).orientation
      (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation) g.chart :=
  g.chart_eq.symm ▸ g.unflattenAt_pos.comp (g.side.oriented.prod cutW.oriented)

lemma inj : Injective g.chart := by
  rw [chart_eq]
  refine (g.side.inj.prodMap cutW.strict.injective).comp ?_
  intro x y e
  exact Subtype.ext ((g.inverse_mem x).2.symm.trans
    ((congrArg g.flatten e).trans (g.inverse_mem y).2))

private lemma met (x) : (x.val.re, (g.unflattenAt x).2) ∈ slitPlane n :=
  g.east x ▸ (g.inverse_mem x).1

private lemma below (x) :
    x.val.im = -g.heightMap x.val.re (g.unflattenAt x).2 :=
  g.east x ▸ (show x.val.im = -g.heightMap (g.unflattenAt x).1 (g.unflattenAt x).2 from
    congrArg Complex.im (g.inverse_mem x).2.symm)

lemma collar {x} (h : |g.transverseCoord x| ≤ 1) :
    x.val.re ∉ PageCuts.punctures n ∧ x.val.im = -g.length x.val.re * g.transverseCoord x := by
  have e : (g.unflattenAt x).2 = g.transverseCoord x := (cut_small h).symm
  refine ⟨(g.met x).resolve_right ((e.symm ▸ h : |(g.unflattenAt x).2| ≤ 1).not_gt),?_⟩
  rw [g.below, e, heightMap_inner g _ h, neg_mul]

lemma collar_tick {x} (h : |g.transverseCoord x| ≤ 1) :
    |x.val.im| ≤ T.width := by
  rw [(g.collar h).2, abs_mul, abs_neg, abs_of_nonneg (g.size _).1]
  exact (mul_le_of_le_one_right (g.size _).1 h).trans (g.size _).2

lemma collar_coord {x : (page n).X} {w} (h : |w| ≤ 1)
    (im : x.val.im = -g.length x.val.re * w) : g.transverseCoord x = w := by
  rw [transverseCoord, show (g.unflattenAt x).2 = w from
    g.heightMap_unique (g.met x) (by rw [heightMap_inner g _ h]; linarith [g.below x]), cutW.inner h]

lemma fills {a w} (u : w ∈ extendedInterval) (h : |w| ≤ 1 → a ∉ PageCuts.punctures n) :
    (g.side a, w) ∈ range g.chart := by
  obtain ⟨w, rfl⟩ := cutW.range_eq.symm ▸ u
  have m : (a, w) ∈ slitPlane n := or_iff_not_imp_right.mpr fun k =>
    h (by rw [cutW.inner (le_of_not_gt k)]; exact le_of_not_gt k)
  let x : (page n).X := ⟨_, g.flatten_bij.mapsTo m⟩
  refine ⟨x, ?_⟩
  rw [g.chart_eq, comp_apply,
    show g.unflattenAt x = (a, w) from g.flatten_bij.invOn_invFunOn.1 m]
  rfl

lemma halfSpace_transverseCoord (d x) :
    x.val ∈ halfSpace d ↔ 0 < orientHeight d (g.transverseCoord x) := by
  let a := x.val.re
  let w := (g.unflattenAt x).2
  have m := g.heightMap_mono a
  have e : g.heightMap a 0 = 0 := by rw [heightMap_inner g _ (by norm_num),mul_zero]
  have zero : cutW.fn 0 = 0 := cutW.inner (by norm_num)
  have uniq : g.heightMap a w = g.heightMap a 0 → w = 0 := g.heightMap_unique (g.met x)
  cases d
  · change 0 < x.val.im ↔ 0 < -(cutW.fn w)
    rw [g.below, neg_pos, neg_pos]
    nth_rw 2 [← zero]
    rw [cutW.strict.lt_iff_lt]
    nth_rw 1 [← e]
    exact ⟨fun t => lt_of_not_ge fun r => t.not_ge (m r),
      fun t => lt_of_le_of_ne (m t.le) (fun k => t.ne (uniq k))⟩
  · change 0 < -x.val.im ↔ 0 < cutW.fn w
    rw [g.below, neg_neg]
    nth_rw 2 [← zero]
    rw [cutW.strict.lt_iff_lt]
    nth_rw 1 [← e]
    exact ⟨fun t => lt_of_not_ge fun r => t.not_ge (m r),
      fun t => lt_of_le_of_ne (m t.le) (fun k => t.ne' (uniq k.symm))⟩

end SeamCoordinates

end PageCuts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Decomposition Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

open LittleDisks Manifold.Collars.InteriorCuts
open Skein.SeamAction (signed)

abbrev OccupiedPort (n : ℕ) := {k : ℕ // (portInterval n k).Nonempty}

instance (n : ℕ) : Finite (OccupiedPort n) :=
  Set.Finite.to_subtype ((finite_Iic (PageCuts.punctures n).ncard).subset (by
    rintro k ⟨x, -, e⟩
    rw [← e]
    exact portIndex_le n x))

def portUnion (n : ℕ) := PortSurface.many (OccupiedPort n)

variable {n : ℕ} {ι : Type} {C : BeltSystem n ι} {T : C.SeamWidth}

namespace SeamCoordinates
variable (g : SeamCoordinates T)

private lemma exists_interval_image (k : OccupiedPort n) :
    ∃ p : LittleDisk ℝ, p.openBall = g.side '' portInterval n k := by
  let s := g.side '' portInterval n k
  have c : IsConnected s :=
    ((portInterval_ord n k).convex.isConnected k.property).image _ g.side.continuous.continuousOn
  have o : IsOpen s :=
    g.side.oriented.regular.isOpenMap _ (portInterval_open _ _)
  have h : s ⊆ Band := by
    rintro _ ⟨x, -, rfl⟩; exact g.side_bound x

  obtain ⟨a, b, ab, e⟩ := frame_Ioo c o ⟨_, fun _ m => (h m).1.le⟩ ⟨_, fun _ m => (h m).2.le⟩
  have hc : Icc a b ⊆ Icc (-1) 1 := by
    have u := closure_mono (e ▸ h : Ioo a b ⊆ Ioo (-1) 1)
    rwa [closure_Ioo ab.ne, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at u
  exact ⟨LittleDisk.interval (hc (left_mem_Icc.mpr ab.le)).1 (hc (right_mem_Icc.mpr ab.le)).2 ab,
    by rw [Homothety.openBall_real, LittleDisk.lo_interval, LittleDisk.hi_interval]; exact e.symm⟩

def portChart (k : OccupiedPort n) := (g.exists_interval_image k).choose

lemma portChart_core (k : OccupiedPort n) : (g.portChart k).openBall = g.side '' portInterval n k :=
  (g.exists_interval_image k).choose_spec

def slitPortEmbedding : SinglePortEmbedding (portUnion n) :=
  portEmbedding _ _ (fun _ => ()) g.portChart fun i j _ y z e => by
    obtain ⟨a, ha, u⟩ :=
      g.portChart_core i ▸ Manifold.Collars.SquareCoordinates.line_core (g.portChart i) y
    obtain ⟨b, hb, v⟩ :=
      g.portChart_core j ▸ Manifold.Collars.SquareCoordinates.line_core (g.portChart j) z
    rw [e] at u
    obtain rfl := g.side.inj (u.trans v.symm)
    exact Subtype.ext (ha.2.symm.trans hb.2)

def bandCoordinate (a : ℝ) : Band := ⟨_, g.side_bound a⟩

lemma bandCoordinate_onto : Surjective g.bandCoordinate := by
  intro y
  obtain ⟨a, ha⟩ := g.range_eq.symm.subset y.property
  exact ⟨a, Subtype.ext ha⟩

lemma slitPortEmbedding_mem (a z) :
    (g.bandCoordinate a, z) ∈ range g.slitPortEmbedding.inc.f ↔ a ∉ PageCuts.punctures n := by
  rw [SinglePortEmbedding.mem]
  change (∃ k : OccupiedPort n, g.side a ∈ (g.portChart k).openBall) ↔ _
  simp only [g.portChart_core]
  constructor
  · rintro ⟨k, b, h, e⟩; exact g.side.inj e ▸ h.1
  · exact fun h => ⟨⟨portIndex n a, a, h, rfl⟩, a, ⟨h, rfl⟩, rfl⟩

def ambientSpace : Manifold.Collars.OrientedManifold 3 where
  toOpenManifold := Manifold.Collars.openSquare.toOpenManifold.prod R
  orientation := Manifold.Orientation.rightFirst Manifold.Collars.openSquare.orientation Manifold.Orientation.realOrientation
  hausdorff := inferInstanceAs (T2Space (Manifold.Collars.openSquare.X × ℝ))
  secondCountable := inferInstanceAs (SecondCountableTopology (Manifold.Collars.openSquare.X × ℝ))

private lemma positive_switch :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        (Manifold.Orientation.rightFirst Manifold.Orientation.bandOrientation
          Manifold.Orientation.realOrientation) Manifold.Orientation.bandOrientation)
      ambientSpace.orientation
      (fun x => ((x.1.1, x.2), x.1.2)) := by
  have nh : ¬Even ((1:ℕ)*1) := by decide
  have s :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.realOrientation Manifold.Orientation.bandOrientation)
        (Manifold.Orientation.rightFirst Manifold.Orientation.bandOrientation
          Manifold.Orientation.realOrientation).neg Prod.swap := by
    have h :=
      Manifold.Orientation.positive_swap Manifold.Orientation.realOrientation
        Manifold.Orientation.bandOrientation
    rw [ite_eq_right nh] at h
    exact h
  have sw :=
    (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.bandOrientation).prod s
  rw [Manifold.Orientation.rightFirst_neg_right] at sw
  change Manifold.Orientation.PreservesOrientation _ (Manifold.Orientation.rightFirst
      (Manifold.Orientation.leftFirst Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation) Manifold.Orientation.realOrientation) _
  rw [Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_no _ nh,
      Manifold.Orientation.rightFirst_neg_left]
  exact ((Manifold.Orientation.positive_assoc Manifold.Orientation.bandOrientation
        Manifold.Orientation.realOrientation Manifold.Orientation.bandOrientation).comp sw).comp
    ((Manifold.Orientation.positive_assoc Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation Manifold.Orientation.realOrientation).inverse
      (Equiv.prodAssoc ..).left_inv (Equiv.prodAssoc ..).surjective).neg

def slitCoordinates (p : (page n).X) := (g.bandCoordinate p.val.re, g.transverseCoord p)

private lemma slitCoordinates_pos :
    Manifold.Orientation.PreservesOrientation (page n).orientation
      (Manifold.Orientation.rightFirst Manifold.Orientation.bandOrientation
        Manifold.Orientation.realOrientation) g.slitCoordinates :=
  (Manifold.Orientation.positive_band_val.prod (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.realOrientation)).of_comp_left
    (Subtype.val_injective.prodMap injective_id) g.chart_positive

lemma slitCoordinates_inj : Injective g.slitCoordinates :=
  fun _ _ h => g.inj (congrArg (Prod.map Subtype.val id) h)

def pageChart : Manifold.Collars.OrientedEmbedding (pageAmbient n) ambientSpace where
  f p := ((g.bandCoordinate p.1.val.re, p.2), g.transverseCoord p.1)
  inj _ _ h := Prod.ext
    (g.slitCoordinates_inj (congrArg (fun x => (x.1.1, x.2)) h)) (congrArg (fun x => x.1.2) h)
  preservesOrientation := by
    rw [Manifold.Collars.cylinder_orientation]
    exact (g.slitCoordinates_pos.prod (Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.bandOrientation)).comp positive_switch

lemma pageChart_mem (p : Manifold.Collars.openSquare.X) (w : ℝ) :
    (p,w) ∈ range g.pageChart.f ↔ w ∈ extendedInterval ∧ (|w| ≤ 1 → p ∈ range g.slitPortEmbedding.inc.f) := by
  constructor
  · rintro ⟨⟨x, z⟩, e⟩
    obtain rfl := congrArg Prod.fst e.symm
    obtain rfl := congrArg Prod.snd e.symm
    exact ⟨g.transverseCoord_bound _, fun h => (g.slitPortEmbedding_mem x.val.re z).mpr
        (g.collar h).1⟩
  · rcases p with ⟨y, z⟩
    obtain ⟨a, rfl⟩ := g.bandCoordinate_onto y
    rintro ⟨m, h⟩
    obtain ⟨x, e⟩ := g.fills m fun l => (g.slitPortEmbedding_mem ..).mp (h l)

    exact ⟨(x, z), Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst e)) rfl)
      (show _ from congrArg (Prod.snd (α := ℝ)) e)⟩

private def collarChart :
    Manifold.Collars.OrientedEmbedding (Manifold.Collars.InteriorCuts.slab (portUnion n).Y)
      ambientSpace where
  f p := (g.slitPortEmbedding.inc.f p.1, p.2.val)
  inj := g.slitPortEmbedding.inc.inj.prodMap Subtype.val_injective
  preservesOrientation := by
    rw [show (Manifold.Collars.InteriorCuts.slab (portUnion n).Y).orientation =
        _ from Manifold.Orientation.withBand_eq _]
    exact g.slitPortEmbedding.inc.preservesOrientation.prod Manifold.Orientation.positive_band_val

private def inducedCollar :
    Manifold.Collars.OrientedEmbedding (Manifold.Collars.InteriorCuts.slab (portUnion n).Y)
      (pageAmbient n) :=
  pull g.collarChart g.pageChart fun p => (g.pageChart_mem ..).mpr
    ⟨⟨lt_trans (by norm_num) p.2.2.1, p.2.2.2.trans (by norm_num)⟩, fun _ => mem_range_self _⟩

private lemma atl_inducedCollar (y t) :
    g.pageChart.f (g.inducedCollar.f (y, t)) = (g.slitPortEmbedding.inc.f y, t.val) :=
  pull_val g.collarChart ..

def cuttingBand : CuttingBand (portUnion n) (pageAmbient n) where
  height p := g.transverseCoord p.1
  continuous := g.pageChart.embedding.continuous.snd
  band := g.inducedCollar
  height_band p := congrArg Prod.snd (g.atl_inducedCollar p.1 p.2)
  fills x h := by
    obtain ⟨y, e⟩ := ((g.pageChart_mem (g.pageChart.f x).1 (g.pageChart.f x).2).mp
      (mem_range_self x)).2 h.le
    exact ⟨(y, ⟨_, abs_lt.mp h⟩), g.pageChart.inj ((g.atl_inducedCollar ..).trans (Prod.ext e rfl))⟩

lemma pageChart_band (y t) :
    g.pageChart.f (g.cuttingBand.band.f (y, t)) = (g.slitPortEmbedding.inc.f y, t.val) :=
  g.atl_inducedCollar ..

/-- Translated height on merging slab. -/
def signedDepth (d) (x : Band) := orientHeight d (sideDepth d x)

lemma signedDepth_eq (d) : signedDepth d = (fun x => x + orientHeight d 1) ∘ Subtype.val := by
  funext x; cases d <;> simp [signedDepth, sideDepth, orientHeight] <;> ring

lemma signedDepth_abs (d x) : |signedDepth d x| = sideDepth d x :=
  (orientHeight_abs ..).trans (abs_of_pos (sideDepth_mem ..).1)

lemma signedDepth_run (d x) : signedDepth d x ∈ extendedInterval :=
  abs_lt.mp (by rw [signedDepth_abs]; exact (sideDepth_mem ..).2)

/-- Inclusion of the merging slab. -/
def sideChart (d : Bool) :
    Manifold.Collars.OrientedEmbedding (Manifold.Collars.InteriorCuts.slab
        Manifold.Collars.openSquare) ambientSpace where
  f := Prod.map id (signedDepth d)
  inj := injective_id.prodMap (fun x y e =>
    sideDepth_inj d (by rw [← signedDepth_abs,← signedDepth_abs,e]))
  preservesOrientation := by
    rw [show (Manifold.Collars.InteriorCuts.slab Manifold.Collars.openSquare).orientation =
        _ from Manifold.Orientation.withBand_eq _, signedDepth_eq]
    exact (Manifold.Orientation.PreservesOrientation.identity Manifold.Collars.openSquare.orientation).prod <|
      Manifold.Orientation.positive_band_val.comp (Manifold.Collars.IncreasingDiffeo.translate _).positive

private lemma fit (d) (x : (g.cuttingBand.U d).X) :
    g.pageChart.f ((g.cuttingBand.side d).f x) ∈ range (sideChart d).f := by
  let p : Manifold.Collars.openSquare.X × ℝ := g.pageChart.f ((g.cuttingBand.side d).f x)
  have e : |(p.2:ℝ)| < 2 := abs_lt.mpr (g.transverseCoord_bound _)
  have m : orientHeight d p.2 ∈ Ioo 0 2 :=
    ⟨g.cuttingBand.height_side d x, lt_of_abs_lt (by rw [orientHeight_abs]; exact e)⟩
  exact ⟨(p.1, fromDepth d m), Prod.ext rfl (show signedDepth d (fromDepth d m) = p.2 from
    by rw [signedDepth,sideDepth_fromDepth,orientHeight_orientHeight])⟩

private def sideTransition (d) :
    Manifold.Collars.OrientedEmbedding (g.cuttingBand.U d)
      (Manifold.Collars.InteriorCuts.slab Manifold.Collars.openSquare) :=
  pull ((g.cuttingBand.side d).comp g.pageChart) (sideChart d) (g.fit d)

private lemma sideChart_sideTransition (d x) :
    (sideChart d).f ((g.sideTransition d).f x) = g.pageChart.f ((g.cuttingBand.side d).f x) :=
  pull_val ((g.cuttingBand.side d).comp g.pageChart) ..

def slitModel (d) : SlitModel g.cuttingBand d where
  mid := single
  entry := g.slitPortEmbedding
  into := g.sideTransition d
  cuff y t := by
    apply (sideChart d).inj
    rw [g.sideChart_sideTransition, g.cuttingBand.meet, g.pageChart_band]
    exact Prod.ext rfl (show (signed d t).val = signedDepth d (seamX d t) from
      by rw [signed_val,signedDepth,sideDepth_seam])
  slit p := by
    have u := g.pageChart_mem p.1 (signedDepth d p.2)
    rw [signedDepth_abs, and_iff_right (signedDepth_run d p.2)] at u
    rw [← u]
    change _ ↔ (sideChart d).f p ∈ range g.pageChart.f
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, (g.sideChart_sideTransition ..).symm⟩
    · rintro ⟨x, e⟩
      obtain ⟨v, rfl⟩ := (g.cuttingBand.side_range d x).mpr (by
        change 0 < orientHeight d (g.pageChart.f x).2
        rw [e]
        change 0 < orientHeight d (orientHeight d _)
        rw [orientHeight_orientHeight]
        exact (sideDepth_mem ..).1)
      exact ⟨v, (sideChart d).inj ((g.sideChart_sideTransition ..).trans e)⟩

lemma sideChart_into (d x) :
    (sideChart d).f ((g.slitModel d).into.f x) = g.pageChart.f ((g.cuttingBand.side d).f x) :=
  g.sideChart_sideTransition ..

end SeamCoordinates
end PageCuts

end

end OAI.Geometry.ExoticSphere
