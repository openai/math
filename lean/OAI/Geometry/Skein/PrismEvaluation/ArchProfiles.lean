import OAI.Geometry.Manifold.CurveTransport
import OAI.Geometry.Skein.CornerCharts
import OAI.Geometry.Skein.RegularProfiles

/-!
Arch and radial profiles describe local deformations of a diagram through isotopic zero sets.
-/

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped ContDiff _root_.Topology

open FramedFamily FramedCurve Manifold.PlanarIsotopy

structure ArchProfile (w : Rectangle) (f : Plane → ℝ) : Prop extends RegularProfile f where
  left : ∃ d > w.left, ∀ x y, x ≤ d → f (x, y) = -1
  right : ∃ d < w.right, ∀ x y, d ≤ x → f (x, y) = -1
  bottom : ∃ d > w.bottom, ∀ x y, y ≤ d → f (x, y) = f (x, w.bottom)
  top : ∃ d < w.top, ∀ x y, d ≤ y → f (x, y) = -1
  exists_zero_bottom : ∃ x, f (x, w.bottom) = 0
  zeroLocus : IsPreconnected (ZeroLocus w f)

private abbrev planeManifold := Manifold.Gluing.OpenManifold.self Plane
  (show Module.finrank ℝ Plane = 2 by simp [Plane])

private abbrev east := Complex.equivRealProdCLM.symm

variable {w : Rectangle} {f g : Plane → ℝ}

lemma ArchProfile.inner (hf : ArchProfile w f) {p} (hp : f p ∈ active) :
    p.1 ∈ Ioo w.left w.right ∧ p.2 < w.top := by
  obtain ⟨_, l, l'⟩ := hf.left
  obtain ⟨_, r, r'⟩ := hf.right
  obtain ⟨_, t, t'⟩ := hf.top
  exact ⟨⟨lt_of_not_ge fun e => hp.1.ne' (l' _ _ (e.trans l.le)),
    lt_of_not_ge fun e => hp.1.ne' (r' _ _ (r.le.trans e))⟩,
    lt_of_not_ge fun e => hp.1.ne' (t' _ _ (t.le.trans e))⟩

lemma ArchProfile.mem (hf : ArchProfile w f) (p) :
    p ∈ ZeroLocus w f ↔ f p = 0 ∧ w.bottom ≤ p.2 := by
  refine ⟨fun h => ⟨h.2, h.1.2.1⟩, ?_⟩
  rintro ⟨e, l⟩
  obtain ⟨a, b⟩ := hf.inner (p := p) (by rw [e]; exact zero_mem_active)
  exact ⟨⟨Ioo_subset_Icc_self a, l, b.le⟩, e⟩

private lemma properCurve_of_archProfile (hf : ArchProfile w f) :
    ProperCurve planeManifold w.inner (ZeroLocus w f) := by
  apply properCurve_of hf.toRegularProfile.compact_zeroLocus
  · rintro p ⟨hp, pi⟩
    have hsmooth : SmoothAt planeManifold R f p :=
      (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => hf.smooth.contDiffAt)
    have ep : f p = 0 := hp.2
    refine (mid_level hsmooth ?_ rfl).congr ?_
    · rw [d_self]
      apply LinearMap.surjective_of_ne_zero (f := (fderiv ℝ f p).toLinearMap)
      intro e
      apply hf.reg p (by rw [ep]; exact zero_mem_active)
      apply ContinuousLinearMap.ext; intro v
      exact LinearMap.congr_fun e v
    · filter_upwards [continuous_snd.continuousAt.eventually
        (eventually_gt_nhds pi.2.1)] with q h
      exact propext (by
        change f q = f p ↔ q ∈ ZeroLocus w f
        change w.bottom < q.2 at h
        simp [hf.mem, ep, h.le])
  · rintro ⟨x, y⟩ ⟨hp, n⟩
    obtain ⟨e, i⟩ := (hf.mem _).mp hp
    obtain ⟨a, c⟩ := hf.inner (p := (x, y)) (by rw [e]; exact zero_mem_active)
    have : w.bottom = y := i.eq_or_lt.resolve_right fun l => n ⟨a, l, c⟩
    subst y
    let s u := f (u, w.bottom)
    have cs : ContDiff ℝ ∞ s := hf.smooth.comp (by fun_prop)
    have sw : s ∘ Prod.fst =ᶠ[𝓝 (x, w.bottom)] f := by
      obtain ⟨_, d, r⟩ := hf.bottom
      filter_upwards [continuous_snd.continuousAt.eventually
        (eventually_lt_nhds d)] with q h
      exact (r q.1 q.2 h.le).symm

    have ds : deriv s x ≠ 0 := by
      intro z
      apply hf.reg (x, w.bottom) (by rw [e]; exact zero_mem_active)
      have z' : fderiv ℝ s x = 0 := by ext; simp [fderiv_eq_smul_deriv,z]
      rw [← sw.fderiv_eq, fderiv_comp _ (cs.differentiable (by simp) _)
        (by fun_prop)]
      simp [z']
    have uniq : ∀ᶠ u in 𝓝 x, s u = 0 → u = x := by
      filter_upwards [eventually_nhdsWithin_iff.mp
        ((cs.differentiable (by simp) x).hasDerivAt.eventually_ne (c := 0) ds)] with y h
      exact fun hy => by_contra fun n => h n hy
    let j t : Plane := (x, t)
    have imm : ImmersionAt R planeManifold j w.bottom :=
      ImmersionAt.of_comp (C := R) (g := Prod.snd) localDiffeoAt_id.immersionAt
        ((smoothAt_self_iff ..).mpr <| Eventually.of_forall fun _ => by dsimp [j]; fun_prop)
        ((smoothAt_self_iff ..).mpr <| Eventually.of_forall fun _ => by fun_prop)
    have emb : Topology.IsEmbedding j := isEmbedding_prodMkRight x
    refine ⟨j, w.bottom, rfl, imm, ?_⟩
    rw [emb.map_nhdsWithin_eq]
    have aux {a b : Set Plane} (m : a =ᶠ[𝓝 (x, w.bottom)] b) :
        𝓝[a] (x, w.bottom) = 𝓝[b] (x, w.bottom) := by
      apply nhdsWithin_eq_nhdsWithin' m
      ext q
      exact and_congr_left fun h => Iff.of_eq h
    apply aux
    filter_upwards [sw, continuous_fst.continuousAt.eventually uniq] with q e' u
    apply propext
    change q ∈ j '' Ici w.bottom ↔ q ∈ ZeroLocus w f
    rw [hf.mem]
    constructor
    · rintro ⟨t, h, rfl⟩
      exact ⟨e'.symm.trans e, h⟩
    · rintro ⟨h, l⟩
      exact ⟨q.2, l, Prod.ext (u (e'.trans h)).symm rfl⟩

private lemma exists_properArc (hf : ArchProfile w f) :
    ∃ r, ProperArc ComplexPlane (east '' w.inner) r ∧ r '' seg = east '' ZeroLocus w f := by
  have h :=
    (properCurve_of_archProfile hf).image (N := ComplexPlane) (i := east) (v := east '' w.inner)
    (fun x _ => (localDiffeoAt_diffeo (A := planeManifold) (B := ComplexPlane) east.toDiffeomorph x).immersionAt)
    east.injective.injOn (fun _ _ => east.injective.mem_set_image)
  obtain ⟨x, hx⟩ := hf.exists_zero_bottom
  have mem : (x, w.bottom) ∈ ZeroLocus w f := (hf.mem _).mpr ⟨hx, le_rfl⟩
  have notin : east (x, w.bottom) ∉ east '' w.inner :=
    mt east.injective.mem_set_image.mp (fun i => lt_irrefl _ i.2.1)
  have con : IsConnected (ZeroLocus w f) := ⟨⟨_, mem⟩, hf.zeroLocus⟩
  obtain ⟨r, rr, _, e⟩ := h.properArc_of_conn (con.image _ east.continuous.continuousOn)
    ⟨mem_image_of_mem _ mem, notin⟩
  exact ⟨r, rr, e⟩

private lemma basin (w : Rectangle) : BoundedDomain (east '' w.inner) := by
  apply boundedDomain_convex (east.toHomeomorph.isOpen_image.mpr (isOpen_Ioo.prod isOpen_Ioo))
    (((nonempty_Ioo.mpr w.left_lt_right).prod (nonempty_Ioo.mpr w.bottom_lt_top)).image _)
  · exact ((convex_Ioo ..).prod (convex_Ioo ..)).linear_image east.toLinearMap
  · exact (w.compact.image east.continuous).isBounded.subset
      (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

private lemma xcut (hf : ArchProfile w f) :
    ∃ k : Set ℝ, IsCompact k ∧ k ⊆ Ioo w.left w.right ∧
      ∀ p : Plane, p.1 ∉ k → f p = -1 := by
  obtain ⟨l, ll, l'⟩ := hf.left
  obtain ⟨r, rr, r'⟩ := hf.right
  refine ⟨Icc l r, isCompact_Icc,
    fun _ i => ⟨ll.trans_le i.1, i.2.trans_lt rr⟩, ?_⟩
  rintro ⟨x, y⟩ i
  rcases le_total x l with hx|hx
  · exact l' x y hx
  exact r' x y (le_of_not_ge fun h => i ⟨hx, h⟩)

private lemma ycut (hf : ArchProfile w f) (hg : ArchProfile w g)
    (same : ∀ x, f (x, w.bottom) = g (x, w.bottom)) :
    ∃ s : Set ℝ, IsCompact s ∧ s ⊆ Ioo w.bottom w.top ∧
      ∀ p : Plane, p.2 ∉ s → f p = g p ∧
       (∀ᶠ q in 𝓝 p, f (q.1, p.2) = f q) := by
  obtain ⟨b, bl, b'⟩ := hf.bottom
  obtain ⟨c, cl, c'⟩ := hg.bottom
  obtain ⟨t, tl, t'⟩ := hf.top
  obtain ⟨u, ul, u'⟩ := hg.top
  refine ⟨Icc (min b c) (max t u), isCompact_Icc,
    fun _ i => ⟨(lt_min bl cl).trans_le i.1, i.2.trans_lt (max_lt tl ul)⟩, ?_⟩

  rintro ⟨x, y⟩ i
  rcases lt_or_ge y (min b c) with h|h
  · obtain ⟨l, m⟩ := lt_min_iff.mp h
    refine ⟨(b' _ _ l.le).trans ((same _).trans (c' _ _ m.le).symm), ?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_lt_nhds l)] with q hq
    exact (b' _ _ l.le).trans (b' q.1 q.2 (show q.2 < b from hq).le).symm
  obtain ⟨l, m⟩ := max_lt_iff.mp (lt_of_not_ge fun e => i ⟨h, e⟩)
  refine ⟨(t' _ _ l.le).trans (u' _ _ m.le).symm, ?_⟩
  filter_upwards [continuous_snd.continuousAt.eventually
    (eventually_gt_nhds l)] with q hq
  exact (t' _ _ l.le).trans (t' q.1 q.2 (show t < q.2 from hq).le).symm

private lemma zeroLoci_isotopic (hf : ArchProfile w f) (hg : ArchProfile w g)
    {c : Set Plane} (cc : IsCompact c) (cs : c ⊆ w.inner)
    (same : EqOn f g cᶜ) :
    IsotopicWithin planeManifold w.inner (ZeroLocus w f) (ZeroLocus w g) := by
  obtain ⟨r, R, x⟩ := exists_properArc hf
  obtain ⟨s, S, y⟩ := exists_properArc hg
  have e : r '' seg =ᶠ[𝓝ˢ (east '' w.inner)ᶜ] s '' seg := by

    have m : (east '' c)ᶜ ∈ 𝓝ˢ (east '' w.inner)ᶜ :=
      (cc.image east.continuous).isClosed.isOpen_compl.mem_nhdsSet.mpr
        (compl_subset_compl.mpr (image_mono cs))
    rw [x, y]
    filter_upwards [m] with z hz
    obtain ⟨p, rfl⟩ := east.surjective z
    apply propext
    have np : p ∉ c := fun i => hz (mem_image_of_mem _ i)
    rw [east.injective.mem_set_image, east.injective.mem_set_image, hf.mem, hg.mem, same np]
  have d := match_properArc (basin w) R S e
  rw [x, y] at d
  have d' := d.embed (B := planeManifold) (i := east.symm)
    (localDiffeoAt_diffeo (A := ComplexPlane) (B := planeManifold) east.symm.toDiffeomorph)
    east.symm.injective
  simpa [image_image] using d'

open scoped _root_.Manifold in
private lemma turn (hg : RegularProfile g) (p : CompactIsotopy planeManifold)
    (inw : p.Within w.inner) :
    RegularProfile (g ∘ p.f 1) ∧ CompactDeformation w.inner g (g ∘ p.f 1) := by
  let q (t : ℝ) : Plane → Plane := p.f t
  have pc : ContDiff ℝ ∞ (fun z : ℝ × Plane => q z.1 z.2) := by
    have i : ContMDiff 𝓘(ℝ, ℝ × Plane)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) ∞ id :=
      (contMDiff_prod_iff _).mpr ⟨contMDiff_iff_contDiff.mpr contDiff_fst,
        contMDiff_iff_contDiff.mpr contDiff_snd⟩
    have cp : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane)
        ∞ (fun z : ℝ × Plane => q z.1 z.2) := p.smooth
    exact contMDiff_iff_contDiff.mp (cp.comp i)
  have v t : RegularProfile (g ∘ q t) := by
    have c : ContDiff ℝ ∞ (q t) :=
      pc.comp (f := fun x : Plane => (t, x)) (by fun_prop)
    refine ⟨hg.smooth.comp c, fun _ => hg.range _, fun x hx h => ?_⟩
    rw [fderiv_comp x (hg.smooth.differentiable (by simp) _) (c.differentiable (by simp) x)]
      at h
    apply hg.reg (p.f t x) hx
    apply ContinuousLinearMap.ext; intro y
    have sur := (localDiffeoAt_diffeo (A := planeManifold) (B := planeManifold) (p.f t) x).bij.2

    rw [d_self] at sur
    obtain ⟨y, rfl⟩ := sur y
    exact ContinuousLinearMap.ext_iff.mp h y
  obtain ⟨_, s, c, e⟩ := inw
  refine ⟨v 1, _, c, s, fun t => g ∘ p.f t, hg.smooth.comp pc, v, ?_, ?_, rfl⟩
  · exact fun t _ hx => congrArg g (e t hx)
  · exact funext fun x => congrArg g (congrFun p.start x)

lemma ArchProfile.compactDeformation (hf : ArchProfile w f) (hg : ArchProfile w g)
    (same : ∀ x, f (x, w.bottom) = g (x, w.bottom)) :
    CompactDeformation w.inner f g := by
  obtain ⟨k, kc, ks, ke⟩ := xcut hf
  obtain ⟨l, lc, ls, le⟩ := xcut hg
  obtain ⟨s, sc, ss, se⟩ := ycut hf hg same
  have off : EqOn f g ((k ∪ l) ×ˢ s)ᶜ := by
    intro p hp
    by_cases m : p.2 ∈ s
    · rw [ke _ (fun i => hp ⟨Or.inl i, m⟩), le _ (fun i => hp ⟨Or.inr i, m⟩)]
    · exact (se _ m).1
  obtain ⟨p, inw, image⟩ := zeroLoci_isotopic hf hg ((kc.union lc).prod sc)
    (prod_mono (union_subset ks ls) ss) off
  obtain ⟨v, r⟩ := turn hg.toRegularProfile p inw
  let q : Plane → Plane := p.f 1
  have e (x) : f x = 0 ↔ g (q x) = 0 := by
    by_cases hx : x ∈ w.inner
    · have hq := inw.maps 1 hx
      change q '' ZeroLocus w f = ZeroLocus w g at image
      have inj : Injective q := (p.f 1).injective
      have m := inj.mem_set_image (s := ZeroLocus w f) (a := x)
      rw [image, hf.mem, hg.mem] at m
      exact ⟨fun a => (m.mpr ⟨a, hx.2.1.le⟩).1,
        fun a => (m.mp ⟨a, hq.2.1.le⟩).1⟩

    · have nx := inw.fixed 1 hx
      rw [show q x = x from nx, off
        (fun i => hx ⟨union_subset ks ls i.1, ss i.2⟩)]
  obtain ⟨m, ms, mc, me⟩ := inw
  let mp : Set Plane := m
  have c : IsCompact mp := mc
  have xcut : (k ∪ l) ∪ Prod.fst '' mp ⊆ Ioo w.left w.right :=
    union_subset (union_subset ks ls) (image_subset_iff.mpr fun _ i => (ms i).1)
  have ycut : s ∪ Prod.snd '' mp ⊆ Ioo w.bottom w.top :=
    union_subset ss (image_subset_iff.mpr fun _ i => (ms i).2)
  refine (mark (w := w) (g := g ∘ q) hf.toRegularProfile v e _ _
    ((kc.union lc).union (c.image continuous_fst)) xcut ?_
    (sc.union (c.image continuous_snd)) ycut ?_).trans r.symm
  · intro x h
    have fx := ke x (fun i => h (.inl (.inl i)))
    refine ⟨?_, .inl fx⟩
    have fixed : q x = x := me 1 (fun i => h (.inr ⟨x, i, rfl⟩))
    rw [fx, comp_apply, fixed, le x (fun i => h (.inl (.inr i)))]
  · intro x h
    have fixed : q x = x := me 1 (fun i => h (.inr ⟨x, i, rfl⟩))
    rw [comp_apply, fixed]
    exact se x (fun i => h (.inl i))

end

end OAI.Geometry.Skein.PrismEvaluation

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology FramedFamily

structure PeakProfile (e : ℝ) (b : ℝ → ℝ) : Prop where
  pos : 0 < e
  even (x) : b (-x) = b x
  regularProfile : RegularProfile (b ∘ Prod.fst)
  mono : AntitoneOn b (Ici 0)
  high : ∀ᶠ x in 𝓝 (0 : ℝ), b x = 1
  low {x} : e ≤ x → b x = -1

namespace PeakProfile

variable {e : ℝ} {b : ℝ → ℝ}
variable (h : PeakProfile e b)

include h

lemma zero : b 0 = 1 := h.high.self_of_nhds

lemma abs_eq (x) : b |x| = b x := by
  rcases le_or_gt 0 x with p|p
  · rw [abs_of_nonneg p]
  · rw [abs_of_neg p, h.even]

lemma low_of {x} (g : e ≤ |x|) : b x = -1 :=
  (h.abs_eq x).symm.trans (h.low g)

lemma exists_zero : ∃ x ∈ Icc 0 e, b x = 0 :=
  intermediate_value_Icc' h.pos.le
    (show Continuous b from h.regularProfile.smooth.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn
    (by rw [h.low le_rfl, h.zero]; norm_num)

lemma middle_of_zero {x} (hx : 0 ≤ x) (hx0 : b x = 0) : x ∈ Ioo 0 e := by
  constructor
  · exact lt_of_le_of_ne hx (by rintro rfl; simp [h.zero] at hx0)
  · exact lt_of_not_ge fun g => by simp [h.low g] at hx0

lemma zeros : IsPreconnected {x | 0 ≤ x ∧ b x = 0} := by
  refine OrdConnected.isPreconnected ⟨?_⟩
  rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ z ⟨xz, zy⟩
  have hz := hx.trans xz
  exact ⟨hz, le_antisymm ((h.mono hx hz xz).trans_eq hx0)
    (hy0 ▸ h.mono hz hy zy)⟩

end PeakProfile

def box {r : ℝ} (hr : 0 < r) : Rectangle := ⟨-r, r, 0, r, by linarith, hr⟩

namespace CornerChart

variable (F : CornerChart) {e : ℝ} {b : ℝ → ℝ}

open scoped Classical in
def lift (b : ℝ → ℝ) (z : XY) :=
  if z.2 ≤ 0 then b z.1
  else if z ∈ F.f '' inside F.d then b (F.g z).1
  else -1

lemma lift_floor {z} (hz : Prod.snd z ≤ 0) : F.lift b z = b z.1 :=
  ite_eq_left hz

lemma lift_inner {p} (hp : p ∈ inside F.d) :
    F.lift b (F.f p) = b p.1 := by
  rw [lift, ite_eq_right (F.north hp).not_ge, ite_eq_left (mem_image_of_mem _ hp), F.left_inv hp]

structure Field (r e : ℝ) : Prop where
  pos : 0 < r
  lt : r < F.d
  cover : square r ⊆ F.f '' inside F.d
  fits : MapsTo F.f (inside e) (square (r/2))
  le : e ≤ r/2

variable {F} {r : ℝ}

lemma lift_square (h : PeakProfile e b) (k : F.Field r e) {z : XY} (n : F.lift b z ≠ -1) :
    |z.1| < r/2 ∧ z.2 < r/2 := by
  by_cases l : z.2 ≤ 0
  · rw [F.lift_floor l] at n
    exact ⟨(lt_of_not_ge fun g => n (h.low_of g)).trans_le k.le,
      l.trans_lt (half_pos k.pos)⟩
  by_cases i : z ∈ F.f '' inside F.d
  · obtain ⟨p, hp, rfl⟩ := i
    rw [F.lift_inner hp] at n
    have q := k.fits (x := p) ⟨⟨hp.1.1, lt_of_not_ge fun g => n (h.low g)⟩, hp.2⟩
    exact ⟨abs_lt.mpr q.1, q.2.2⟩
  · simp [lift, l, i] at n

lemma lift_zero (h : PeakProfile e b) :
    ∀ᶠ z : XY in 𝓝 0, F.lift b z = b z.1 := by
  obtain ⟨v, v0, V⟩ := Metric.mem_nhds_iff.mp h.high
  obtain ⟨a, a0, a1⟩ := exists_between (lt_min v0 F.pos)
  obtain ⟨r, ⟨r0, ra⟩, cov⟩ := F.covers (show a ∈ Ioo 0 F.d from ⟨a0, (lt_min_iff.mp a1).2⟩)
  filter_upwards [continuous_fst.abs.continuousAt.eventually
      (eventually_lt_nhds (show |(0:XY).1| < r by simpa)),
    continuous_snd.continuousAt.eventually (eventually_lt_nhds r0)] with z zx zy
  rcases le_or_gt z.2 0 with l|l
  · exact F.lift_floor l
  obtain ⟨p, hp, rfl⟩ := cov ⟨abs_lt.mp zx, l, zy⟩
  rw [F.lift_inner (inside_mono (lt_min_iff.mp a1).2.le hp)]
  have b1 {x} (hx : |x| < a) : b x = 1 := V (by simpa using hx.trans (lt_min_iff.mp a1).1)
  rw [b1 ((abs_of_pos hp.1.1).trans_lt hp.1.2), b1 (zx.trans ra)]

lemma lift_bottom (h : PeakProfile e b) (k : F.Field r e) :
    ∃ d > 0, ∀ z : XY, z.2 < d → F.lift b z = b z.1 := by
  have n (x) (hx : x ∈ Icc (-r) r) :
      ∀ᶠ z : XY in 𝓝 (x, 0), F.lift b z = b z.1 := by
    by_cases x0 : x = 0
    · subst x; exact lift_zero h
    have x' : |x| ∈ Ioo 0 F.d := ⟨abs_pos.mpr x0,(abs_le.mpr hx).trans_lt k.lt⟩
    filter_upwards [F.covers_above_axis x'] with z hz
    rcases le_or_gt z.2 0 with l|l
    · exact F.lift_floor l
    rw [lift, ite_eq_right l.not_ge, ite_eq_left (hz l).1, (hz l).2, h.abs_eq]
  obtain ⟨d, d0, D⟩ := Metric.mem_nhds_iff.mp (tube isCompact_Icc n)
  refine ⟨d, d0, fun z y => ?_⟩
  rcases le_or_gt z.2 0 with l|l
  · exact F.lift_floor l
  rcases le_or_gt |z.1| r with x|x
  · exact D (by simpa [abs_of_pos l] using y) _ (abs_le.mp x)
  have far := (half_lt_self k.pos).trans x
  rw [h.low_of (k.le.trans far.le)]
  exact not_ne_iff.mp fun n => far.asymm (lift_square h k n).1

open scoped ContDiff

lemma lift_regularProfile (h : PeakProfile e b) (k : F.Field r e) : RegularProfile (F.lift b) := by
  let g := F.lift b
  let t : XY → ℝ := b ∘ Prod.fst
  suffices J : ∀ z, ContDiffAt ℝ ∞ g z ∧ g z ∈ closed ∧
      (g z ∈ active → fderiv ℝ g z ≠ 0) from
    ⟨contDiff_iff_contDiffAt.mpr (fun z => (J z).1), fun z => (J z).2.1, fun z => (J z).2.2⟩
  have V : RegularProfile t := h.regularProfile
  intro z
  rcases le_or_gt z.2 0 with l|l
  · obtain ⟨d, d0, D⟩ := lift_bottom h k
    have eq : g =ᶠ[𝓝 z] t := by
      filter_upwards [continuous_snd.continuousAt.eventually
        (eventually_lt_nhds (l.trans_lt d0))] with _ using D _
    rw [eq.self_of_nhds, eq.fderiv_eq]
    exact ⟨V.smooth.contDiffAt.congr_of_eventuallyEq eq, V.range z, V.reg z⟩
  by_cases zin : z ∈ square r
  · have eq : g =ᶠ[𝓝 z] t ∘ F.g := by
      filter_upwards [square_open.mem_nhds zin] with p hp
      dsimp [g, t]; rw [lift, ite_eq_right hp.2.1.not_ge, ite_eq_left (k.cover hp)]
    rw [eq.self_of_nhds, eq.fderiv_eq]
    have bh := F.localDiffeoAt_g (k.cover zin)
    have sm : ContDiffAt ℝ ∞ F.g z :=
      ((smoothAt_self_iff ..).mp bh.smoothAt).self_of_nhds

    refine ⟨(V.smooth.contDiffAt.comp z sm).congr_of_eventuallyEq eq, V.range _, ?_⟩
    rw [fderiv_comp _ (V.smooth.differentiable (by simp) _) (sm.differentiableAt (by simp))]
    intro tz e
    apply V.reg _ tz
    have bj := bh.bij
    rw [d_self] at bj
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := bj.surjective w
    exact DFunLike.congr_fun e v

  have lt := half_lt_self k.pos
  have maxz : r/2 < max |z.1| z.2 := lt.trans_le (le_of_not_gt fun p =>
    zin ⟨abs_lt.mp (max_lt_iff.mp p).1, l, (max_lt_iff.mp p).2⟩)
  have eq : g =ᶠ[𝓝 z] fun _ => -1 := by
    filter_upwards [(continuous_fst.abs.max continuous_snd).continuousAt.eventually
      (eventually_gt_nhds maxz)] with _ x
    exact not_ne_iff.mp fun n => x.asymm (max_lt_iff.mpr (lift_square h k n))
  rw [eq.self_of_nhds]
  exact ⟨contDiffAt_const.congr_of_eventuallyEq eq, by constructor <;> norm_num,
    fun g => (lt_irrefl _ g.1).elim⟩

lemma lift_zeroLocus (h : PeakProfile e b) (k : F.Field r e) :
    IsPreconnected (ZeroLocus (box k.pos) (F.lift b)) := by
  let S : Set XY := {x | 0 ≤ x ∧ b x = 0} ×ˢ Icc 0 1
  have ed := (k.le.trans_lt (half_lt_self k.pos)).trans k.lt
  have sub : S ⊆ strip F.d := by
    rintro p ⟨⟨hx, hx0⟩, ht⟩
    exact ⟨⟨hx, (h.middle_of_zero hx hx0).2.trans ed⟩, ht⟩
  suffices e : ZeroLocus (box k.pos) (F.lift b) = F.f '' S by
    rw [e]
    exact (h.zeros.prod isPreconnected_Icc).image _ (F.continuous.mono sub)
  ext ⟨x, y⟩
  change ((x ∈ Icc (-r) r ∧ y ∈ Icc 0 r) ∧ F.lift b (x, y) = 0) ↔ _
  constructor
  · rintro ⟨⟨-, hy, -⟩, g⟩
    rcases hy.eq_or_lt with rfl|hy
    · rw [F.lift_floor le_rfl] at g
      change b x = 0 at g
      rcases le_total 0 x with hx | hx
      · have i := h.middle_of_zero hx g
        exact ⟨(x, 1), ⟨⟨hx, g⟩, by norm_num⟩, F.top ⟨i.1, i.2.trans ed⟩⟩
      · have l := neg_nonneg.mpr hx
        rw [← h.even] at g
        have i := h.middle_of_zero l g
        refine ⟨(-x, 0), ⟨⟨l, g⟩, by norm_num⟩, ?_⟩
        rw [F.bottom ⟨i.1, i.2.trans ed⟩, neg_neg]
    · obtain ⟨lx, ly⟩ := lift_square h k (z := (x, y)) (by rw [g]; norm_num)
      obtain ⟨p, hp, eq⟩ := k.cover (square_mono (half_lt_self k.pos).le ⟨abs_lt.mp lx, hy, ly⟩)
      rw [← eq, F.lift_inner hp] at g
      exact ⟨p, ⟨⟨hp.1.1.le, g⟩, Ioo_subset_Icc_self hp.2⟩, eq⟩
  · rintro ⟨⟨u, t⟩, ⟨⟨hx, g⟩, t0, t1⟩, e⟩
    dsimp at hx g t0 t1
    have i := h.middle_of_zero hx g
    have d : 0 ≤ y ∧ F.lift b (x, y) = 0 := by
      rcases t0.eq_or_lt with rfl|t0
      · rw [F.bottom ⟨i.1, i.2.trans ed⟩] at e
        cases e; exact ⟨le_rfl, (F.lift_floor le_rfl).trans ((h.even _).trans g)⟩
      rcases t1.eq_or_lt with rfl|t1
      · rw [F.top ⟨i.1, i.2.trans ed⟩] at e
        cases e; exact ⟨le_rfl, (F.lift_floor le_rfl).trans g⟩
      have m : (u, t) ∈ inside F.d := ⟨⟨i.1, i.2.trans ed⟩, t0, t1⟩
      rw [← e, F.lift_inner m]
      have := F.north m
      rw [e] at this
      exact ⟨this.le, g⟩
    obtain ⟨lx, ly⟩ := lift_square h k (z := (x, y)) (by rw [d.2]; norm_num)
    have l := (half_lt_self k.pos)
    exact ⟨⟨abs_le.mp (lx.trans l).le, d.1, (ly.trans l).le⟩, d.2⟩

lemma archProfile (h : PeakProfile e b) (k : F.Field r e) :
    ArchProfile (box k.pos) (F.lift b) where
  toRegularProfile := lift_regularProfile h k
  left := ⟨-(r/2), neg_lt_neg (half_lt_self k.pos),
    fun x y l => not_ne_iff.mp fun n => (abs_lt.mp (lift_square h k n).1).1.not_ge l⟩
  right := ⟨r/2, half_lt_self k.pos,
    fun x y l => not_ne_iff.mp fun n => (abs_lt.mp (lift_square h k n).1).2.not_ge l⟩
  top := ⟨r/2, half_lt_self k.pos, fun x y l => not_ne_iff.mp fun n =>
    (lift_square h k n).2.not_ge l⟩
  bottom := by
    obtain ⟨d, d0, D⟩ := lift_bottom h k
    exact ⟨d/2, half_pos d0, fun x y l => (D _ (l.trans_lt (half_lt_self d0))).trans
      (F.lift_floor (z := (x, 0)) le_rfl).symm⟩
  exists_zero_bottom := by
    obtain ⟨x, _, hx⟩ := h.exists_zero
    exact ⟨x, (F.lift_floor le_rfl).trans hx⟩
  zeroLocus := lift_zeroLocus h k

lemma Field.shrink (k : F.Field r e) {e'} (le : e' ≤ e) :
    F.Field r e' :=
  { k with fits := k.fits.mono_left (inside_mono le), le := le.trans k.le }

lemma exists_field (F : CornerChart) {a : ℝ} (ha : a ∈ Ioo 0 F.d) :
    ∃ r ∈ Ioo 0 a, ∃ e ∈ Ioo 0 r,
      F.Field r e ∧ square r ⊆ F.f '' inside a := by
  obtain ⟨r, hr, cov⟩ := F.covers ha
  obtain ⟨e, ⟨e0, he⟩, m⟩ := F.fits (half_pos hr.1)
  have l := (lt_min_iff.mp he).1
  exact ⟨r, hr, e, ⟨e0, l.trans (half_lt_self hr.1)⟩,
    ⟨hr.1, hr.2.trans ha.2, cov.trans (image_mono (inside_mono ha.2.le)), m, l.le⟩, cov⟩

end CornerChart

end

end OAI.Geometry.Skein.PrismEvaluation
