import OAI.Geometry.ExoticSphere.PageCuts.MinimalCuts

/-!
Lowering an arc and its nested arcs removes a return to the same edge.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

variable {n : ℕ} {c : Set ℂ} {δ : ℝ}

lemma vertical {x : tracks c} {d} (u : Uniform c δ) {z : ℂ}
    (e : z.re = x.val) (a : signedHeight d z ∈ Ico 0 δ) :
    (z : ℂ) ∈ halfComponent c d x := by
  -- Connect to the foot.
  let f := pointAtHeight d x.val
  have line : MapsTo f (Ico 0 δ) (half c d) := by
    intro t m
    refine ⟨(u _ ?_).mpr x.property, show 0 ≤ signedHeight d (pointAtHeight ..) by rw [signedHeight_pointAtHeight]; exact m.1⟩
    rw [← abs_signedHeight d, signedHeight_pointAtHeight, abs_of_nonneg m.1]
    exact m.2
  have ct : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ => (pointAtHeight_imm ..).continuous
  refine (isPreconnected_Ico.image _ ct.continuousOn).subset_connectedComponentIn
    ⟨0, ⟨le_rfl, a.1.trans_lt a.2⟩, pointAtHeight_zero _ _⟩ line.image_subset ?_
  exact ⟨_, a, show pointAtHeight d x.val _ = z from e ▸ pointAtHeight_signedHeight d z⟩

private def halfComponents (c : Set ℂ) (d : Bool) (I : Set ℝ) :=
  ⋃ x : tracks c, ⋃ (_ : x.val ∈ I), halfComponent c d x

private lemma partition (h : TransverseCut n c) (u : Uniform c δ)
    (d) (x y : tracks c) (yx : y = h.mate d x) (xy : x < y) :
    ∃ S T : Set ℂ, IsCompact S ∧ IsCompact T ∧ half c d = S ∪ T ∧ Disjoint S T ∧
      ∀ z, signedHeight d z ∈ Ico 0 δ →
        ((z ∈ S ↔ z.re ∈ tracks c ∧ z.re ∈ Icc x.val y.val) ∧
         (z ∈ T ↔ z.re ∈ tracks c \ Icc x.val y.val)) := by
  let I := Icc x.val y.val
  have closedMate (w : tracks c) :
      w.val ∈ I ↔ (h.mate d w).val ∈ I := by
    change x ≤ w ∧ w ≤ y ↔ x ≤ h.mate d w ∧ h.mate d w ≤ y
    subst y
    by_cases wx : w = x
    · subst w; simp [xy.le]
    by_cases wy : w = h.mate d x
    · subst w; simp [xy.le, h.twice d x]
    have mt : h.mate d w ≠ x := fun e => wy (e ▸ (h.twice d w).symm)
    have my := (h.twice d).injective.ne wx
    have k := h.noncross d wx wy
    grind
  let S := halfComponents c d I
  let T := halfComponents c d Iᶜ
  have : Finite (tracks c) := h.finite
  have cp J : IsCompact (halfComponents c d J) :=
    isCompact_iUnion fun v => isCompact_iUnion fun _ => (h.halfComponent_regular d v).compact
  have sub J : halfComponents c d J ⊆ half c d :=
    iUnion_subset fun _ => iUnion_subset fun _ => halfComponent_sub

  have sep : Disjoint S T := by
    rw [disjoint_left]
    intro z m k
    obtain ⟨v, i, vz⟩ := mem_iUnion₂.mp m
    obtain ⟨w, j, wz⟩ := mem_iUnion₂.mp k
    have : (w.val : ℂ) ∈ halfComponent c d v := halfComponent_eq wz vz ▸ base d w
    rcases h.ends.mp this with rfl|rfl
    · exact j i
    · exact j ((closedMate _).mp i)
  refine ⟨S, T, cp _, cp _, Subset.antisymm ?_ (union_subset (sub _) (sub _)), sep, ?_⟩
  · intro z m
    obtain ⟨v, vz⟩ := h.arches m
    exact (em (v.val ∈ I)).imp (fun i => mem_iUnion₂.mpr ⟨v, i, vz⟩)
      (fun j => mem_iUnion₂.mpr ⟨v, j, vz⟩)
  intro z a
  have tr J (m : z ∈ halfComponents c d J) : z.re ∈ tracks c :=
    (u z (by rw [← abs_signedHeight d, abs_of_nonneg a.1]; exact a.2)).mp (sub J m).1
  have go J (m : z.re ∈ tracks c) (i : z.re ∈ J) : z ∈ halfComponents c d J :=
    mem_iUnion₂.mpr ⟨⟨_, m⟩, i, vertical u rfl a⟩
  exact ⟨⟨fun m => ⟨tr I m, by
            by_contra k
            exact disjoint_left.mp sep m (go Iᶜ (tr I m) k)⟩,
           fun k => go I k.1 k.2⟩,
         ⟨fun m => ⟨tr Iᶜ m, fun i =>
            disjoint_left.mp sep (go I (tr Iᶜ m) i) m⟩,
           fun k => go Iᶜ k.1 k.2⟩⟩

/-- Squeeze a compact set into a neighborhood of a closed interval, fixing the interval and a
neighborhood of it. -/
lemma exists_compression {a b : ℝ} (ab : a ≤ b) {K U : Set ℝ}
    (c : IsCompact K) (o : IsOpen U) (sub : Icc a b ⊆ U) :
    ∃ p : Manifold.Collars.IncreasingDiffeo, p =ᶠ[𝓝ˢ (Icc a b)] id ∧ MapsTo p K U := by
  obtain ⟨l, la, lo⟩ : ∃ l, l < a ∧ Icc l a ⊆ U := by
    obtain ⟨r, pos, k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (sub ⟨le_rfl, ab⟩))
    rw [Real.closedBall_eq_Icc] at k
    exact ⟨_, sub_lt_self a pos, (Icc_subset_Icc le_rfl (le_add_of_nonneg_right pos.le)).trans k⟩
  obtain ⟨h, bh, hi⟩ : ∃ h, b < h ∧ Icc b h ⊆ U := by
    obtain ⟨r, pos, k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (sub ⟨ab, le_rfl⟩))
    rw [Real.closedBall_eq_Icc] at k
    exact ⟨_, lt_add_of_pos_right b pos, (Icc_subset_Icc (sub_le_self _ pos.le) le_rfl).trans k⟩
  obtain ⟨m, L⟩ := (c.insert l).bddBelow
  obtain ⟨n, rest⟩ := (c.insert h).bddAbove
  have ma : m < a := lt_of_le_of_lt (L (mem_insert _ _)) la
  have bn : b < n := lt_of_lt_of_le bh (rest (mem_insert _ _))
  let p := Manifold.Collars.IncreasingDiffeo.translate (l - m)
  have pm : p m = l := by change m + (l - m) = _; ring
  let q := Manifold.Collars.IncreasingDiffeo.translate (h - n)
  have qn : q n = h := by change n + (h - n) = _; ring
  obtain ⟨f, i, j, mi, ja, left, right⟩ :=
    p.splice Manifold.Collars.IncreasingDiffeo.refl ma (pm.trans_lt la)
  obtain ⟨g, k, r, bk, rn, left', right'⟩ := f.splice q bn (by
    rw [qn, right b (ja.le.trans ab)]
    exact bh)
  refine ⟨g, ?_, fun x hx => ?_⟩
  · apply eventually_nhdsSet_iff_forall.mpr
    rintro x ⟨a', b'⟩
    filter_upwards [Ioo_mem_nhds (ja.trans_le a') (b'.trans_lt bk)] with y hy
    exact (left' y hy.2.le).trans (right y hy.1.le)
  · have gx := g.mono (L (.inr hx))
    rw [left' _ (ma.le.trans (ab.trans bk.le)), left _ mi.le, pm] at gx
    have xg := g.mono (rest (.inr hx))
    rw [right' _ rn.le, qn] at xg
    rcases le_total (g x) a with l'|l'
    · exact lo ⟨gx, l'⟩
    rcases le_total (g x) b with h'|h'
    · exact sub ⟨l', h'⟩
    exact hi ⟨h', xg⟩

section Replace

/-- Replace a group of arches by moving it away from the others, keeping the tips fixed as
germs. -/
private lemma replace_group (h : TransverseCut n c) (d) {S T}
    (s : IsCompact S) (t : IsCompact T)
    (eq : half c d = S ∪ T) (sep : Disjoint S T)
    {f : ℂ → ℂ} (loc : ∀ z, Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane f z)
      (inj : Injective f)
    (fresh : Disjoint (f '' S) T)
    (pres : ∀ z, f z ∈ halfSpace d ↔ z ∈ halfSpace d)
    (fix : ∀ z ∈ S \ halfSpace d, f =ᶠ[𝓝 z] id) :
    IsotopicWithin ComplexPlane (halfSpace d) (half c d) (f '' S ∪ T) := by
  obtain ⟨g, e, e'⟩ := Topology.GermGluing.pair s.isClosed t.isClosed
    (show f =ᶠ[𝓝ˢ (S ∩ T)] id by
      rw [disjoint_iff_inter_eq_empty.mp sep]
      apply eventually_nhdsSet_iff_forall.mpr; simp)
  have es {z} (m : z ∈ S) := (e.filter_mono (nhds_le_nhdsSet m)).eq_of_nhds
  have et {z} (m : z ∈ T) : g z = z := (e'.filter_mono (nhds_le_nhdsSet m)).eq_of_nhds
  have ig : InjOn g (half c d) := by
    rw [eq, injOn_union sep]
    refine ⟨fun _ m _ k a => inj ((es m).symm.trans (a.trans (es k))),
      fun _ m _ k a => (et m).symm.trans (a.trans (et k)), ?_⟩
    intro z m y k a
    rw [es m, et k] at a
    exact disjoint_left.mp fresh ⟨z, m, a⟩ k
  have reg z (m : z ∈ half c d) : ImmersionAt ComplexPlane ComplexPlane g z := by
    rcases eq.subset m with ms|mt
    · exact ((loc z).congr (e.symm.filter_mono (nhds_le_nhdsSet ms))).immersionAt
    · exact (localDiffeoAt_id.congr (e'.symm.filter_mono (nhds_le_nhdsSet mt))).immersionAt
  have ct : ContinuousOn g (half c d) :=
    fun _ m => (reg _ m).continuous.continuousWithinAt
  have pg z (m : z ∈ half c d) : g z ∈ halfSpace d ↔ z ∈ halfSpace d := by
    rcases eq.subset m with ms|mt
    · rw [es ms]; exact pres z
    · rw [et mt]
  have off : MapsTo g (half c d \ halfSpace d) (halfSpace d)ᶜ :=
    fun _ m a => m.2 ((pg _ m.1).mp a)
  have fixG z (m : z ∈ half c d \ halfSpace d) : g =ᶠ[𝓝 z] id := by
    rcases eq.subset m.1 with ms|mt
    · exact (e.filter_mono (nhds_le_nhdsSet ms)).trans (fix _ ⟨ms, m.2⟩)
    · exact e'.filter_mono (nhds_le_nhdsSet mt)
  have image : g '' half c d = f '' S ∪ T := by
    rw [eq, image_union, image_congr (show EqOn g f S from fun _ m => es m),
      image_congr (show EqOn g id T from fun _ m => et m), image_id]
  rw [← image]
  have a := h.surf d
  refine halfSpace_isotopy d a (a.image reg ig pg) (h.grounded d)
    ((h.grounded d).image ct off) ?_ ?_
  · intro z m
    by_cases mz : z ∈ half c d
    · have E := compact_map a.compact ct ig mz
      have F := fixG z ⟨mz, m⟩
      rw [map_congr (F.filter_mono nhdsWithin_le_nhds), map_id,
          show g z = z from F.eq_of_nhds] at E
      exact nhdsWithin_eq_iff_eventuallyEqSet.mp E
    · have nz : z ∉ g '' half c d := by
        rintro ⟨w, k, rfl⟩
        have E : g w = w := (fixG w ⟨k, fun i => m ((pg _ k).mpr i)⟩).eq_of_nhds
        exact mz (E.symm ▸ k)
      filter_upwards [a.compact.isClosed.isOpen_compl.mem_nhds mz,
        (a.compact.image_of_continuousOn ct).isClosed.isOpen_compl.mem_nhds nz] with y n m
      exact propext (iff_of_false n m)
  · intro z w k
    have K := k.image ct off ig
    rwa [show g z = z from (fixG _ k.1).eq_of_nhds,
         show g w = w from (fixG _ k.symm.1).eq_of_nhds] at K

end Replace

private lemma obstruction (h : MinimalCut n c) (d) {κ : ℝ} (pos : 0 < κ)
    {t : Set ℂ} (dr : IsotopicWithin ComplexPlane (puncturedPlane n) c t)
    (safe : ∀ z ∈ t, signedHeight d z ∈ Icc 0 (2*κ) → z.re ∉ PageCuts.punctures n)
    {rest : Set ℝ} (ss : rest ⊂ tracks c)
    (band : ∀ z, signedHeight d z ∈ Ioo κ (3*κ) → (z ∈ t ↔ z.re ∈ rest)) :
    False := by
  let χ := Real.smoothTransition
  let g (v : ℝ) (z : ℂ) := pointAtHeight d z.re (signedHeight d z - χ v * (2*κ))
  let i (v : ℝ) (z : ℂ) := pointAtHeight d z.re (signedHeight d z + χ v * (2*κ))
  have l v : LeftInverse (i v) (g v) := by
    intro z; simp [i, g, signedHeight_pointAtHeight, pointAtHeight_re, pointAtHeight_signedHeight]
  have r v : RightInverse (i v) (g v) := by
    intro z; simp [i, g, signedHeight_pointAtHeight, pointAtHeight_re, pointAtHeight_signedHeight]
  have stay v : MapsTo (g v) t (puncturedPlane n) := by
    intro z m k
    have real : (z.re : ℂ) = g v z := hole_real k
    have E : signedHeight d z = χ v * (2*κ) := by
      have := congrArg (signedHeight d) real
      unfold g at this
      rwa [signedHeight_real, signedHeight_pointAtHeight, eq_comm, sub_eq_zero] at this

    refine safe z m ?_ (show (z.re : ℂ) ∈ Pages.PlanarCurves.punctures n from real.symm ▸ k)
    rw [E]
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (by positivity),
      mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)⟩
  have : SecondCountableTopology ComplexPlane.X := inferInstanceAs (SecondCountableTopology ℂ)
  have move : IsotopicWithin ComplexPlane (puncturedPlane n) c (g 1 '' t) := by
    refine dr.trans (isotopic_of_family (M := ComplexPlane)
        (h.pearl.isotopicWithin dr).smoothJordanCurve.compact (open_puncturedPlane _) ?_ ?_ stay ?_)
    · intro z
      exact smooth_pointAtHeight d (smooth_realpart smoothAt_snd)
        ((smooth_signedHeight d smoothAt_snd).sub
        ((smoothAt_fst.postSmoothAt (smoothAt_of_global Real.smoothTransition.contDiff.contMDiff _)).mul
          (smoothAt_const _)))
    · exact fun v => ⟨i v, fun _ => smooth_pointAtHeight d (smooth_realpart smoothAt_id)
        ((smooth_signedHeight d smoothAt_id).add (smoothAt_const _)), l v, r v⟩
    · ext z : 1
      simp [g, χ, pointAtHeight_signedHeight]
  have exactmem z (b : |z.im| < κ) : z ∈ g 1 '' t ↔ z.re ∈ rest := by
    have a : signedHeight d (i 1 z) ∈ Ioo κ (3*κ) := by
      rw [← abs_signedHeight d, abs_lt] at b
      simp only [i, χ, Real.smoothTransition.one, one_mul, signedHeight_pointAtHeight]
      constructor <;> linarith [b.1, b.2]
    exact (show z ∈ g 1 '' t ↔ i 1 z ∈ t from
      ⟨by rintro ⟨y,m,rfl⟩; rwa [l],
       fun m => ⟨_, m, r 1 z⟩⟩).trans (band _ a)
  have T : tracks (g 1 '' t) = rest := Set.ext fun x => exactmem (x : ℂ) (by simpa using pos)
  refine ss.2 (eq_of_subset_of_ncard_le ss.1 ?_ h.finite).symm.subset
  rw [← T]
  exact h.minimal _ ⟨h.pearl.isotopicWithin move, κ, pos, fun z b => T ▸ exactmem z b⟩ move

private def push (d) (p q : Manifold.Collars.IncreasingDiffeo) (z : ℂ) :=
  pointAtHeight d (p z.re) (q (signedHeight d z))

private lemma push_left (d) (p q) : LeftInverse (push d p.symm q.symm) (push d p q) := by
  intro z
  simp [push, pointAtHeight_re, signedHeight_pointAtHeight, p.left, q.left,
      pointAtHeight_signedHeight]

private lemma smooth_push (d) (p q) (z) : SmoothAt ComplexPlane ComplexPlane (push d p q) z :=
  smooth_pointAtHeight d ((smooth_realpart smoothAt_id).postSmoothAt (p.localDiffeoAt _).smoothAt)
    ((smooth_signedHeight d smoothAt_id).postSmoothAt (q.localDiffeoAt _).smoothAt)

private lemma here_push (d) (p q) (z) :
    Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (push d p q) z :=
  (ImmersionAt.of_comp (C := ComplexPlane) (g := push d p.symm q.symm)
    (by rw [(push_left d p q).id]; exact localDiffeoAt_id.immersionAt)
    (smooth_push ..) (smooth_push ..)).localDiffeoAt rfl

private lemma no_return (h : MinimalCut n c) (d)
    (x y : tracks c) (xy : x < y) (yx : y = h.mate d x)
    (e : portIndex n y = portIndex n x) :
    False := by
  obtain ⟨δ, pos, u⟩ := h.uniform
  obtain ⟨S, T, s, t, eq, sep, low⟩ := partition h.toTransverseCut u d x y yx xy
  let I := Icc x.val y.val
  let rest := tracks c \ I
  have ss : rest ⊂ tracks c :=
    ⟨sdiff_subset, fun k => (k x.property).2 ⟨le_rfl, xy.le⟩⟩
  let U := portInterval n (portIndex n x) \ rest
  have o : IsOpen U :=
    (portInterval_open _ _).sdiff (h.finite.subset ss.1).isClosed
  have sub : I ⊆ U := by
    refine subset_sdiff.mpr ⟨?_, disjoint_left.mpr fun _ i j => j.2 i⟩
    exact (portInterval_ord ..).out (h.in_portInterval x.property)
      (e ▸ h.in_portInterval y.property)
  let κ := δ / 4
  have κpos : 0 < κ := by unfold κ; positivity
  have gap : 3 * κ < δ := by unfold κ; linarith
  obtain ⟨p, pf, pi⟩ := exists_compression xy.le (s.image Complex.continuous_re) o sub
  obtain ⟨q, qf, qi⟩ := exists_compression (le_refl (0 : ℝ)) (s.image (signedHeight d).continuous)
    isOpen_Iio (fun _ m => lt_of_le_of_lt m.2 κpos)
  have q0 : q 0 = 0 :=
    (qf.filter_mono (nhds_le_nhdsSet (show 0 ∈ Icc (0 : ℝ) 0 by simp))).eq_of_nhds
  let f := push d p q
  have Ssub : S ⊆ half c d := eq ▸ subset_union_left
  have little : ∀ z ∈ f '' S, signedHeight d z < κ ∧ z.re ∈ U := by
    rintro _ ⟨z, m, rfl⟩
    exact ⟨by unfold f push; rw [signedHeight_pointAtHeight]; exact qi (mem_image_of_mem _ m),
      pi (mem_image_of_mem _ m)⟩
  have rep : IsotopicWithin ComplexPlane (halfSpace d) (half c d) (f '' S ∪ T) := by
    refine replace_group h.toTransverseCut d s t eq sep (here_push d p q)
      (push_left d p q).injective ?_ ?_ ?_
    · rw [disjoint_left]
      intro z m k
      have a : signedHeight d z ∈ Ico 0 δ :=
        ⟨(show z ∈ half c d from eq ▸ Or.inr k).2, by linarith [(little z m).1]⟩
      exact (little z m).2.2 ((low _ a).2.mp k)
    · intro z
      change 0 < signedHeight d (pointAtHeight ..) ↔ 0 < signedHeight d z
      rw [signedHeight_pointAtHeight]
      nth_rw 1 [← q0]
      exact q.strict.lt_iff_lt
    · rintro z ⟨m, k⟩
      have a := (dry_iff.mp ⟨Ssub m, k⟩).2
      have re : z.re ∈ I := ((low z (by simp [a, pos])).1.mp m).2
      filter_upwards [
        (Complex.continuous_re.tendsto z).eventually
          (pf.filter_mono (nhds_le_nhdsSet re)),
        ((signedHeight d).continuous.tendsto z).eventually
          (qf.filter_mono (nhds_le_nhdsSet (show signedHeight d z ∈ Icc (0:ℝ) 0 by simp [a])))]
        with w e₁ e₂
      exact show push d p q w = w from by
        rw [push, e₁, e₂]; exact pointAtHeight_signedHeight _ _
  have move : IsotopicWithin ComplexPlane (puncturedPlane n) c ((f '' S ∪ T) ∪ half c (!d)) := by
    have dr := (rep.union (other_side c d)).mono (halfSpace_subset_puncturedPlane n d)
    rwa [union_halves] at dr
  refine obstruction h d κpos move ?_ ss ?_
  · intro z m a
    rcases m with ((sf|t)|o)
    · exact (little z sf).2.1.1
    · exact h.pearl.sub
        (((low z ⟨a.1, by linarith [a.2]⟩).2.mp t).1)
    · have b : signedHeight d z = 0 := le_antisymm (le_of_not_gt (other_side c d o)) a.1
      exact (show (z.re : ℂ) ∈ puncturedPlane n from (real_of_signedHeight_zero b).symm ▸
          h.pearl.sub o.1)
  · intro z a
    have b : 0 < signedHeight d z := κpos.trans a.1
    have sf : z ∉ f '' S := fun k => (little z k).1.not_gt a.1
    have o : z ∉ half c (!d) := fun k => other_side c d k b
    rw [mem_union, or_iff_left o, mem_union, or_iff_right sf]
    exact (low z ⟨b.le, a.2.trans gap⟩).2

lemma MinimalCut.reducedCut (h : MinimalCut n c) : ReducedCut n c :=
  ⟨h.toTransverseCut, fun d x e =>
    (lt_or_gt_of_ne (h.mate_ne d x)).elim
      (fun m => no_return h d _ _ m (h.twice d x).symm e.symm)
      (fun m => no_return h d _ _ m rfl e)⟩

end PageCuts

end

end OAI.Geometry.ExoticSphere
