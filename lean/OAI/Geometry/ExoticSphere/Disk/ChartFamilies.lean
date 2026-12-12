import OAI.Geometry.ExoticSphere.Disk.AxialRescaling

/-!
Varying the scale gives families of equivalent charts and transports chart predicates between their
endpoints.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

private abbrev Y := R.prod (TangleCategory.Euclidean 2)

variable {M : OpenManifold 3} {o : Orientation.Field M}
variable {L : ℝ → M.X → Y.X} {x : M.X}

lemma exists_family_of_charts
    (h : ∀ t ∈ seg, L t x = axialCoordinates 0 ∧
      SmoothAt (R.prod M) Y (uncurry L) (t, x) ∧ Manifold.Orientation.PreservesOrientationAt o pairWind (L t) x)
    {U} (u : U ∈ 𝓝 x) :
    ∃ (f : ℝ → Solid → M.X) , ∃ N ∈ 𝓝 (0 : Solid),
      ∀ t ∈ seg, f t 0 = x ∧ ∀ p ∈ N,
        f t p ∈ U ∧ L t (f t p) = axialCoordinates p ∧
        Manifold.Orientation.PreservesOrientationAt spaceOrientation o (f t) p ∧
        SmoothAt (R.prod ambientSpace) M (uncurry f) (t, p) := by
  let : Nonempty M.X := ⟨x⟩
  let F : ℝ × M.X → ℝ × Y.X := fun z => (z.1, L z.1 z.2)
  have here t (p : t ∈ seg) : LocalDiffeoAt (R.prod M) (R.prod Y) F (t, x) :=
    (imm_over (h t p).2.1 (LocalDiffeoAt.immersionAt (h t p).2.2.regular)).localDiffeoAt rfl
  let : T2Space (R.prod Y).X :=
    inferInstanceAs (T2Space (ℝ × ℝ × Skein.Euclidean 2))
  obtain ⟨s, u', inj⟩ := immersion_inj_near (A := R.prod M) (B := R.prod Y) (f := F)
    (compact_seg.prod (isCompact_singleton (x := x)))
    (by rintro ⟨t, y⟩ ⟨p, rfl⟩; exact (here t p).immersionAt)
    (by rintro ⟨t, y⟩ ⟨p, rfl⟩ ⟨t', y'⟩ ⟨p', e⟩ q; have eq := congrArg Prod.fst q; exact Prod.ext eq e.symm)
  let : Nonempty (R.prod M).X := ⟨(0, x)⟩
  let G : ℝ × Y.X → M.X := Prod.snd ∘ invFunOn F s
  have left t (p : t ∈ seg) : G ∘ F =ᶠ[𝓝 (t, x)] Prod.snd :=
    eventually_of_mem (nhds_le_nhdsSet (show (t, x) ∈ seg ×ˢ {x} from ⟨p, rfl⟩) u')
      fun _ k => congrArg Prod.snd (inj.leftInvOn_invFunOn k)

  let f := fun t p => G (t, axialCoordinates p)
  have ctr t (i : t ∈ seg) : f t 0 = x := by
    unfold f; rw [← (h _ i).1]; exact (left t i).eq_of_nhds
  let P := fun p t => f t p ∈ U ∧ L t (f t p) = axialCoordinates p ∧
    Manifold.Orientation.PreservesOrientationAt spaceOrientation o (f t) p ∧
    SmoothAt (R.prod ambientSpace) M (uncurry f) (t, p)
  suffices n : ∀ᶠ p in 𝓝 (0 : Solid), ∀ t ∈ seg, P p t from
    ⟨f, _, n, fun t i => ⟨ctr t i, fun _ k => k t i⟩⟩
  refine eventually_uniform_on compact_seg ?_
  intro t i
  refine (continuous_swap.continuousAt (x := ((0 : Solid), t))).eventually
    (p := fun z => P z.2 z.1) ?_
  have q := here t i
  have sG : SmoothAt (R.prod Y) M G (t, axialCoordinates 0) := by
    rw [← (h _ i).1]
    refine q.localDiffeoAt_inv.smoothAt.snd.congr ?_
    change _ =ᶠ[𝓝 (F (t, x))] _
    exact q.lift (by
      filter_upwards [q.left, left t i] with y e d
      exact (congrArg Prod.snd e).trans d.symm)
  have pos :
      Manifold.Orientation.PreservesOrientationAt pairWind o (fun y => G (t, y))
        (axialCoordinates 0) := by
    rw [← (h _ i).1]
    exact (h t i).2.2.of_comp_right (((Manifold.Orientation.PreservesOrientation.identity
            _).pointwise x).germ
      ((left t i).comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)).symm)
  have sA :
      SmoothAt (R.prod ambientSpace) (R.prod Y) (fun z => (z.1, axialCoordinates z.2))
        (t, (0 : Solid)) :=
    smoothAt_fst.pair (smoothAt_snd.comp_smoothMap (LocalDiffeoAt.smoothAt (axisCoordRadial_pos.regular _)))
  have sf : SmoothAt (R.prod ambientSpace) M (uncurry f) (t, (0 : Solid)) := sA.comp_smoothMap sG
  have right : ∀ᶠ z in 𝓝 (t, axialCoordinates 0), L z.1 (G z) = z.2 := by
    rw [← (h _ i).1]
    exact q.lift ((left t i).mono fun z e => congrArg (L z.1) e)
  have mem : U ∈ 𝓝 (uncurry f (t, (0 : Solid))) :=
    show U ∈ 𝓝 (f t 0) from by rwa [ctr t i]
  filter_upwards [sf.continuous mem, sA.continuous.eventually right,
    sf.near_positive ((axisCoordRadial_pos.pointwise (0 : Solid)).comp pos),
    sf.near] with _ m e p s
  exact ⟨m, e, p, s⟩

variable {g : ℝ → M.X → Skein.Euclidean 2}

lemma visit_slot {a : ℝ → M.X → ℝ}
    (h : ∀ t ∈ seg, TimeAt o (g t) (a t) x ∧
      SmoothAt (R.prod M) R (uncurry a) (t, x) ∧
      SmoothAt (R.prod M) (TangleCategory.Euclidean 2) (uncurry g) (t, x))
    {U} (u : U ∈ 𝓝 x) {K} (k : x ∈ interior K) :
    ∃ f : ℝ → Solid → M.X,
      (∀ t ∈ seg, AdaptedChart o (g t) x (f t) ∧ a t ∘ f t =ᶠ[𝓝 0] axisCoord) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ seg,
        (∃ c : Chart o, Casts r (f t) c ∧ AlignedChart (g t) K r c ∧ c.area ⊆ U) ∧
        ∀ p ∈ barrel, SmoothAt (R.prod ambientSpace) M (fun z => f z.1 (r • (show Solid from z.2)))
          (t, p) := by
  let L t := pairRead (g t) (a t)
  obtain ⟨f, N, n, p⟩ := exists_family_of_charts (o := o) (L := L)
    (fun t i => let ⟨e, s, q⟩ := h t i; ⟨e.2, s.pair q, e.1⟩)
    (inter_mem u (isOpen_interior.mem_nhds k))
  refine ⟨f, fun t i => ?_, ?_⟩
  · have d : L t ∘ f t =ᶠ[𝓝 0] axialCoordinates :=
      eventually_of_mem n fun _ y => ((p t i).2 _ y).2.1
    exact ⟨⟨(p t i).1, ((p t i).2 _ (mem_of_mem_nhds n)).2.2.1, d.fun_comp Prod.snd⟩,
      d.fun_comp Prod.fst⟩
  have e := concentrate (show ∀ᶠ p in 𝓝 (0 : Solid), p ∈ N from n)
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r q (j : 0 < r) t i
  have d := (p t i).2
  have z y (m : y ∈ barrel) := d (r • y) (subset_of_mem_nhdsSet q m)
  constructor
  · have inj : InjOn (fun y => f t (r • y)) barrel :=
      fun y m w v h => smul_right_injective _ j.ne' (axisCoordRadial_injective
        ((z y m).2.1.symm.trans ((congrArg (L t) h).trans (z w v).2.1)))
    let c : Chart o := ⟨_, fun y m => ((pos_scale j).pointwise _).comp (z y m).2.2.1, inj⟩
    refine ⟨c, rfl, ⟨image_subset_iff.mpr fun y m => (z y m).1.2, ?_⟩,
      image_subset_iff.mpr fun y m => (z y m).1.1⟩
    filter_upwards [q] with y m
    exact (congrArg Prod.snd (d _ m).2.1).trans (radial_smul ..)
  intro y m
  exact ((smoothAt_fst (A := R) (B := ambientSpace) (z := (t, y))).pair
      (smoothAt_scale (smoothAt_const r) smoothAt_snd)).comp_smoothMap (z y m).2.2.2

variable [T2Space M.X] {I : Type} [Finite I]
variable {m : ColoredLink M} {points : I → M.X}

abbrev AtScale (m : ColoredLink M) (g : M.X → Skein.Euclidean 2) (K : Set M.X)
    (f : I → Solid → M.X) (r : ℝ) (c : I → Chart o) :=
  SeparatedCharts m g K r c ∧ ∀ i, Casts r (f i) (c i)

lemma visit_path (s : DistinctCenters m points)
    (q : ∀ t ∈ seg, DefiningMap M m.red (g t))
    (sf : ∀ t ∈ seg, ∀ x ∈ TangleCategory.support m.red,
      SmoothAt (R.prod M) (TangleCategory.Euclidean 2) (uncurry g) (t, x))
    {a : I → ℝ → M.X → ℝ}
    (pa : ∀ i, ∀ t ∈ seg, PositiveCoordinate o m (a i t) (points i) ∧
      SmoothAt (R.prod M) R (uncurry (a i)) (t, points i)) :
    ∃ (K : Set M.X) (f : ℝ → I → Solid → M.X),
      (∀ t ∈ seg, TubularNeighborhood m (g t) K ∧
        ∀ i, AdaptedChart o (g t) (points i) (f t i) ∧
          a i t ∘ f t i =ᶠ[𝓝 0] axisCoord) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∃ c d : I → Chart o,
          AtScale m (g 0) K (f 0) r c ∧ AtScale m (g 1) K (f 1) r d ∧
          ChartEquivalence c (parallelFrame m (g 0) K r) d (parallelFrame m (g 1) K r) := by

  obtain ⟨K, _, w⟩ := exists_tubularNeighborhood (P := R) compact_seg q sf Filter.univ_mem
  obtain ⟨U, u, d⟩ := (finite_range points).t2_separation
  choose f stands visit using fun i => visit_slot
    (fun t j => ⟨(positiveCoordinate_iff (q t j _ (s.mem i))).mp (pa i t j).1, (pa i t j).2, sf t j _ (s.mem i)⟩)
    ((u _).2.mem_nhds (u _).1)
    ((w _ seg_zero).1.inside (s.mem i))
  refine ⟨K, fun t i => f i t, fun t j => ⟨(w t j).1, fun i => stands i t j⟩, ?_⟩
  have st := eventually_regularRadius (P := R) compact_seg (fun t j => (w t j).1)
    (fun t j y m => ((w t j).2 y m).continuous)
  filter_upwards [eventually_all.mpr visit, st] with r v spool
  have stat t (j : t ∈ seg) : ∃ c : I → Chart o, AtScale m (g t) K (fun i => f i t) r c := by
    choose c casts stop area using fun i => (v i t j).1
    exact ⟨c, ⟨spool t j, fun {i l} n =>
      (d (mem_range_self i) (mem_range_self l) (s.inj.ne n)).mono (area i) (area l),
      stop⟩, casts⟩
  obtain ⟨b, c, wig, cb, cc⟩ := equivalent_endpoints (fun t i (p : Solid) => f i t (r • p))
    (fun t j => let ⟨c, t', cs⟩ := stat t j; ⟨c, t'.centeredPresentation.markedFrame, cs⟩)
    (fun t j i p m => ((v i t j).2 p m).smoothGermWithin)
    (family_ref spool (fun t j => (w t j).2) (fun _ _ => smoothAt_const _))
  obtain ⟨b', sb, cb'⟩ := stat _ seg_zero
  obtain ⟨c', sc, cc'⟩ := stat _ seg_one
  rw [show b = b' from chart_ext (fun i => (cb i).trans (cb' i).symm),
    show c = c' from chart_ext (fun i => (cc i).trans (cc' i).symm)] at wig
  exact ⟨_, _, ⟨sb, cb'⟩, ⟨sc, cc'⟩, wig⟩

private def shiftMix {E : Type} [Add E] [SMul ℝ E]
    {Z : Type} (g h : Z → E) (t : ℝ) (x : Z) :=
  (1-t) • g x + t • h x

private lemma mix_zero {E : Type} [AddCommGroup E] [Module ℝ E] {Z : Type} (g h : Z → E) :
    shiftMix g h 0 = g :=
  funext fun _ => by simp [shiftMix]

private lemma mix_one {E : Type} [AddCommGroup E] [Module ℝ E] {Z : Type} (g h : Z → E) :
    shiftMix g h 1 = h :=
  funext fun _ => by simp [shiftMix]

omit [T2Space M.X] in
private lemma mix_definingMap {g h : M.X → Skein.Euclidean 2}
    (q : DefiningMap M m.red g) (p : DefiningMap M m.red h) (t : ℝ) :
    DefiningMap M m.red (shiftMix g h t) := by
  intro x i
  obtain ⟨s, z, j⟩ := q x i
  obtain ⟨r, y, k⟩ := p x i
  have a := (smoothAt_const (B := R) (1-t)).smul s
  have b := (smoothAt_const (B := R) t).smul r
  refine ⟨a.add b, by simp [shiftMix, z, y], (a.d_add b).trans ?_⟩
  erw [(smoothAt_const (B := R) (1-t)).d_smul s, (smoothAt_const (B := R) t).d_smul r, z, y, j, k]
  simp [← add_smul]

omit [Finite I] [T2Space M.X] in
private lemma exists_positiveCoordinate {g K r} {c : I → Chart o} (h : SeparatedCharts m g K r c)
    (i : I) :
    ∃ a, PositiveCoordinate o m a (centers c i) ∧ a ∘ unscale (c i) r =ᶠ[𝓝 0] axisCoord :=
  let ⟨a, t, e⟩ := (h.localCharts.adaptedChart i).time
  ⟨a, (positiveCoordinate_iff (h.definingMap _ (h.center i))).mpr t, e⟩

omit [T2Space M.X] in
private lemma mix_smoothAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {n : ℕ} {eqn : Module.finrank ℝ E = n} {g h : M.X → E}
    (s : SmoothAt M (OpenManifold.self E eqn) g x) (r : SmoothAt M (OpenManifold.self E eqn) h x)
      (t : ℝ) :
    SmoothAt (R.prod M) (OpenManifold.self E eqn) (uncurry (shiftMix (E := E) g h)) (t, x) :=
  let v := smoothAt_fst (A := R) (B := M) (z := (t, x))
  (((smoothAt_const (B := R) (1 : ℝ)).sub v).smul (smoothAt_snd.comp_smoothMap s)).add
    (v.smul (smoothAt_snd.comp_smoothMap r))

lemma CenteredPresentation.chartEquivalence {c d : I → Chart o} {v w}
    (h : CenteredPresentation m points c v) (k : CenteredPresentation m points d w) :
    ChartEquivalence c v d w := by
  obtain ⟨rfl, g, K, r, u, rfl⟩ := h
  obtain ⟨e, g', L, r', u', rfl⟩ := k
  choose a p t using exists_positiveCoordinate u
  choose b q t' using exists_positiveCoordinate u'
  obtain ⟨N, f, s, w⟩ := visit_path u.centeredPresentation.distinctCenters (g := shiftMix g g')
    (fun t _ => mix_definingMap u.definingMap u'.definingMap t)
    (fun t _ x j => mix_smoothAt (u.definingMap x j).smoothAt (u'.definingMap x j).smoothAt t)
    (a := fun i => shiftMix (a i) (b i)) (o := o)
    (fun i t j =>
      let q' : PositiveCoordinate o m (b i) (centers c i) := e ▸ q i
      ⟨(p i).mix q' j, mix_smoothAt (p i).smoothAt q'.smoothAt t⟩)
  have z := s _ seg_zero; have l := s _ seg_one
  simp only [mix_zero, mix_one] at z l w

  rw [← e] at l
  have left := u.equivalent_at_small_scale z.1 (f 0)
    (fun i => (u.localCharts.adaptedChart i).unique (t i) (z.2 i).1 (z.2 i).2)
  have right := u'.equivalent_at_small_scale l.1 (f 1)
    (fun i => (u'.localCharts.adaptedChart i).unique (t' i) (l.2 i).1 (l.2 i).2)
  obtain ⟨_, ⟨L, R⟩, _, _, sL, sR, w⟩ := ((left.and right).and w).exists
  exact (L _ sL.2 sL.1).trans (w.trans (R _ sR.2 sR.1).symm)

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
variable {I J : Type} {x : I → M.X} {c : I → Chart o} {w : Frame M}

structure ChartPredicate (o : Orientation.Field M) where
  predicate {I : Type} (c : I → Chart o) (w : Frame M) : Option I → Prop
  reindex {I J : Type} [Finite I] [Finite J]
    (e : I ≃ J) {d : J → Chart o} {w} : MarkedFrame d w →
    ∀ i, predicate (d ∘ e) w i ↔ predicate d w (i.map e)
  chartEquivalence {I : Type} [Finite I] {c d : I → Chart o} {v w} : ChartEquivalence c v d w →
    ∀ i, predicate c v i ↔ predicate d w i
  merge {J : Type} [Finite J] {c : Chart o} {tail : J → Chart o} {p w} :
    OrderedAxialRescaling p → DistinguishedSlot c tail w →
    MarkedFrame (subcharts c tail singleScale) w → MarkedFrame (subcharts c tail p) w →
    (predicate (subcharts c tail singleScale) w none ↔ predicate (subcharts c tail p) w none) ∧
    predicate (subcharts c tail p) w (some (.inl true)) ∧
    (predicate (subcharts c tail p) w (some (.inl false)) → predicate (subcharts c tail singleScale) w (some (.inl ())))

lemma CenteredPresentation.sub (s : CenteredPresentation m x c w) {e : J → I} (i : Injective e) :
    CenteredPresentation m (x ∘ e) (c ∘ e) w := by
  obtain ⟨rfl, _, _, _, u, rfl⟩ := s
  exact ⟨rfl, _, _, _, ⟨u.toRegularRadius, fun _ _ h => u.apart (i.ne h),
        fun _ => u.alignedChart _⟩, rfl⟩

namespace ChartPredicate

variable (P : ChartPredicate o)

def checks (m : ColoredLink M) (S : Set M.X) (q : Option M.X) : Prop :=
  ∃ (I : Type) (_ : Finite I) (x : I → M.X) (c : I → Chart o) (w : Frame M) (i : Option I),
    CenteredPresentation m x c w ∧ range x = S ∧ i.map x = q ∧ P.predicate c w i

variable [T2Space M.X]

lemma test [Finite I] (s : CenteredPresentation m x c w) (i) :
    P.predicate c w i ↔ P.checks m (range x) (i.map x) := by
  refine ⟨fun h => ⟨_, inferInstance, _, _, _, _, s, rfl, rfl, h⟩, ?_⟩
  rintro ⟨J, _, y, d, v, j, t, r, q, k⟩
  choose f e using fun a => (show x a ∈ range y by rw [r]; exact mem_range_self _)
  have bij : Bijective f := by
    constructor
    · intro a b h; exact s.distinctCenters.inj (by rw [← e, ← e, h])
    · intro b
      obtain ⟨a, h⟩ := (show y b ∈ range x by rw [← r]; exact mem_range_self _)
      exact ⟨a, t.distinctCenters.inj ((e a).trans h)⟩
  let g := Equiv.ofBijective f bij
  have eq : y ∘ g = x := funext e
  have sub : CenteredPresentation m x (d ∘ g) v := eq ▸ t.sub g.injective
  rw [P.chartEquivalence (s.chartEquivalence sub) i, P.reindex g t.markedFrame,
    show i.map g = j from Option.map_injective t.distinctCenters.inj (by rw [Option.map_map,eq,q])]
  exact k

variable [SecondCountableTopology M.X]

lemma varies [Finite I] {Z : Type*} {ℓ : Filter Z} {y : Z → I → M.X}
    (s : DistinctCenters m x) (i : Option I)
    (h : ∀ i, Tendsto (fun z => y z i) ℓ (𝓝[TangleCategory.support m.red] (x i))) :
    ∀ᶠ z in ℓ,
      P.checks m (range (y z)) (i.map (y z)) ↔ P.checks m (range x) (i.map x) := by
  obtain ⟨_, _, t⟩ := s.centeredPresentation o
  filter_upwards [t.slide h] with z k
  obtain ⟨_, _, u, w⟩ := k
  rw [← P.test t, ← P.test u, P.chartEquivalence w]

end ChartPredicate

abbrev adjoinPoint (S : Set M.X) (x : M.X) : Unit ⊕ S → M.X :=
  Sum.elim (fun _ => x) Subtype.val

variable {S : Set M.X}

lemma distinctCenters_lead (h : S ⊆ TangleCategory.support m.red) {x} (i : x ∈ TangleCategory.support m.red) (n : x ∉ S) :
    DistinctCenters m (adjoinPoint S x) where
  mem
    | .inl _ => i
    | .inr j => h j.2
  inj := by
    have ne (a : S) : x ≠ a.val := fun e => n (e.symm ▸ a.2)
    rintro (_|a) (_|b) e
    · rfl
    · exact (ne b e).elim
    · exact (ne a e.symm).elim
    · exact congrArg Sum.inr (Subtype.ext e)

lemma range_lead (x) : range (adjoinPoint S x) = insert x S := by
  refine subset_antisymm ?_ (insert_subset ⟨.inl (), rfl⟩ (fun y i => ⟨.inr ⟨y, i⟩, rfl⟩))
  rintro _ ⟨_|j,rfl⟩
  · exact .inl rfl
  · exact .inr j.2

variable [T2Space M.X] [SecondCountableTopology M.X]

lemma exists_distinguished_chart (o : Orientation.Field M) (h : S ⊆ TangleCategory.support m.red) (f : S.Finite)
    {x} (i : x ∈ S) :
    ∃ (J : Type) (_ : Finite J) (c : Unit ⊕ J → Chart o)
      (g : M.X → Skein.Euclidean 2) (K : Set M.X) (r : ℝ),
      SeparatedCharts m g K r c ∧ range (centers c) = S ∧ midpoint (firstChart c) = x := by
  have t := distinctCenters_lead (show S \ {x} ⊆ _ from sdiff_subset.trans h) (h i) (by simp)
  let := (f.sdiff (t := {x})).fintype
  obtain ⟨c, _, e, _, _, _, s, _⟩ := t.centeredPresentation o
  exact ⟨_,inferInstance,c,_,_,_,s,by rw [e,range_lead,insert_sdiff_singleton,insert_eq_of_mem i],
    congrFun e (.inl ())⟩

namespace ChartPredicate

variable (P : ChartPredicate o)

lemma insert_slide (h : S ⊆ TangleCategory.support m.red) (f : S.Finite)
    {y} (i : y ∈ TangleCategory.support m.red) (n : y ∉ S)
    (q : Option M.X) (k : ∀ x, q = some x → x ∈ S) :
    ∀ᶠ z in 𝓝[TangleCategory.support m.red] y, P.checks m (insert z S) q ↔ P.checks m (insert y S) q := by
  obtain ⟨b, e⟩ : ∃ b : Option (Unit ⊕ S), ∀ x, b.map (adjoinPoint S x) = q := by
    cases q
    · exact ⟨none, fun _ => rfl⟩
    · exact ⟨some (.inr ⟨_, k _ rfl⟩), fun _ => rfl⟩
  let := f.fintype
  simp_rw [← range_lead]

  suffices ∀ᶠ z in 𝓝[TangleCategory.support m.red] y,
      P.checks m (range (adjoinPoint S z)) (b.map (adjoinPoint S z)) ↔
      P.checks m (range (adjoinPoint S y)) (b.map (adjoinPoint S y)) by simpa only [e]
  apply P.varies (distinctCenters_lead h i n)
  rintro (_|j)
  · exact tendsto_id
  · exact tendsto_const_nhdsWithin (h j.2)

omit [SecondCountableTopology M.X] in
lemma collar [Finite J] {c : Unit ⊕ J → Chart o} {g K r}
    (h : SeparatedCharts m g K r c) (z : ℝ) (nz : z ≠ 0) (sm : |z| < 1/8) :
    let q := midpoint (firstChart c)
    let S := range (centers c)
    let T := insert (axisPoint (firstChart c) z) S
    (P.checks m T none ↔ P.checks m S none) ∧
    (z < 0 → P.checks m T (some q)) ∧
    (0 < z → P.checks m T (some q) → P.checks m S (some q)) := by
  dsimp only
  obtain ⟨p, o, a, b⟩ := doubleStrand_axialRescaling z nz sm
  have solo : CenteredPresentation m (centers c) _ _ :=
    centers_lead c ▸ (h.refine_half_scale lead_apart).centeredPresentation
  have duo := (h.refine_half_scale o.apart).centeredPresentation
  obtain ⟨cost, right, left⟩ := P.merge o h.distinguishedSlot solo.markedFrame duo.markedFrame
  obtain ⟨q, r⟩ := doubleStrand_range c a b
  rw [← r]
  refine ⟨(P.test duo none).symm.trans (cost.symm.trans (P.test solo none)), ?_, ?_⟩
  · intro zneg
    rw [decide_eq_true zneg] at q
    exact (show midpoint _ = _ from q.symm) ▸ (P.test duo (some _)).mp right
  · intro zpos h
    rw [decide_eq_false zpos.not_gt] at q
    exact (P.test solo (some (.inl ()))).mp (left ((P.test duo (some _)).mpr
      (by rw [Option.map_some,q]; exact h)))

lemma insert_collision (h : S ⊆ TangleCategory.support m.red) (f : S.Finite) {y} (i : y ∈ S) :
    ∀ᶠ z in 𝓝[TangleCategory.support m.red] y, P.checks m (insert z S) none ↔ P.checks m S none := by
  obtain ⟨J, _, c, g, K, r, t, rfl, rfl⟩ := exists_distinguished_chart o h f i
  filter_upwards [t.near_center (.inl ())] with _ e
  obtain ⟨z, sm, rfl⟩ := e
  by_cases nz : z = 0
  · rw [nz, insert_eq_of_mem (show axisPoint _ 0 ∈ _ from i)]
  exact (P.collar t z nz sm).1

private lemma invariant_iff {A : Type} [TopologicalSpace A] {S L : Set A} (h : S ⊆ L)
    (c : IsPreconnected S) (p : A → Prop)
    (e : ∀ x ∈ S, ∀ᶠ y in 𝓝[L] x, p y ↔ p x)
    {x y} (i : x ∈ S) (j : y ∈ S) :
    p x ↔ p y := by
  let : TopologicalSpace Prop := ⊥
  let : DiscreteTopology Prop := ⟨rfl⟩
  exact iff_of_eq (c.constant (f := p) (fun z k =>
    tendsto_const_nhds.congr' (((e z k).filter_mono (nhdsWithin_mono z h)).mono
      fun _ r => propext r.symm)) i j)

lemma add (h : S ⊆ TangleCategory.support m.red) (f : S.Finite) {y z} (i : y ∈ TangleCategory.support m.red)
    (j : z ∈ S) (k : z ∈ connectedComponentIn (TangleCategory.support m.red) y) :
    P.checks m (insert y S) none ↔ P.checks m S none := by
  have w := connectedComponentIn_subset y (F := TangleCategory.support m.red)
  have d x (n : x ∈ connectedComponentIn (TangleCategory.support m.red) y) :
      ∀ᶠ u in 𝓝[TangleCategory.support m.red] x,
        P.checks m (insert u S) none ↔ P.checks m (insert x S) none := by
    by_cases l : x ∈ S
    · rw [insert_eq_of_mem l]; exact P.insert_collision h f l
    exact P.insert_slide h f (w n) l none (by simp)
  simpa only [insert_eq_of_mem j] using invariant_iff w isPreconnected_connectedComponentIn
    (fun u => P.checks m (insert u S) none) d (mem_connectedComponentIn i) k

lemma union [Finite I] (s : DistinctCenters m x) (hit : Hits m x)
    (h : S ⊆ TangleCategory.support m.red) (f : S.Finite) :
    P.checks m (S ∪ range x) none ↔ P.checks m (range x) none := by
  induction S, f using Set.Finite.induction_on with
  | empty => rw [empty_union]
  | @insert y S n f ih =>
    have i := h (mem_insert y S)
    obtain ⟨a, j⟩ := hit y i
    have k : S ⊆ _ := (subset_insert y S).trans h
    rw [insert_union, P.add (union_subset k (range_subset_iff.mpr s.mem))
      (f.union (finite_range _)) i (.inr (mem_range_self a)) j]
    exact ih k

lemma invariant [Finite I] [Finite J]
    {d : J → Chart o} {v}
    (s : CompletePresentation m c w) (t : CompletePresentation m d v) :
    P.predicate c w none ↔ P.predicate d v none := by
  refine (P.test s.centeredPresentation none).trans (Iff.trans ?_
      (P.test t.centeredPresentation none).symm)
  have u := P.union s.centeredPresentation.distinctCenters s.1
    (range_subset_iff.mpr t.centeredPresentation.distinctCenters.mem) (finite_range _)
  rw [union_comm] at u
  exact u.symm.trans (P.union t.centeredPresentation.distinctCenters t.1
    (range_subset_iff.mpr s.centeredPresentation.distinctCenters.mem) (finite_range _))

omit [SecondCountableTopology M.X] in
private lemma punctured (x : M.X) (o : Orientation.Field M) (hx : x ∈ TangleCategory.support m.red) :
    IsPreconnected (connectedComponentIn (TangleCategory.support m.red) x \ {x}) := by
  obtain ⟨f, c, t, rfl⟩ := m.compactFramingRed.orientedLoop o hx
  rw [← c.component m.compactFramingRed (mem_range_self _)]
  let g : ℝ → Circle := fun y => t * (spin 1)⁻¹ * spin y
  have e : g 1 = t := inv_mul_cancel_right _ _
  have gs : SurjOn g (Ioc 0 1) univ := by
    intro z _
    obtain ⟨y, hy, h⟩ := spin_bij.surjOn (mem_univ ((t * (spin 1)⁻¹)⁻¹ * z))
    exact ⟨y, hy, by unfold g; rw [h, mul_inv_cancel_left]⟩
  have cg : Continuous g :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun y =>
      (LocalDiffeoAt.smoothAt (spin_positive.regular y)).continuous)
  suffices (f ∘ g) '' Ioo 0 1 = range f \ {f t} by
    rw [← this]
    exact isPreconnected_Ioo.image _
      (((continuous_iff_continuousAt.mpr fun y => (c.smoothAt y).continuous).comp cg).continuousOn)
  apply subset_antisymm
  · rintro _ ⟨y, h, rfl⟩
    refine ⟨mem_range_self _, fun d => ?_⟩
    have q : g y = g 1 := (c.inj d).trans e.symm
    exact h.2.ne (spin_bij.injOn (Ioo_subset_Ioc_self h) (right_mem_Ioc.mpr zero_lt_one)
      (mul_left_cancel q))

  · rintro _ ⟨⟨z, rfl⟩, n⟩
    obtain ⟨y, h, rfl⟩ := gs (mem_univ z)
    exact ⟨_, ⟨h.1, lt_of_le_of_ne h.2 (by rintro rfl; exact n (congrArg f e))⟩, rfl⟩

omit [SecondCountableTopology M.X] in
omit [T2Space M.X] in
private lemma target
    {c : Unit ⊕ J → Chart o} {g K r} (h : SeparatedCharts m g K r c)
    {z : ℝ} (sm : |z| ≤ 1) (nz : z ≠ 0) :
    axisPoint (firstChart c) z ∈ connectedComponentIn (TangleCategory.support m.red) (midpoint (firstChart c)) \
      {midpoint (firstChart c)} := by
  have sc : Continuous (fun x : ℝ => (((x,0),0) : Solid)) := by fun_prop
  have cp : ContinuousOn (axisPoint (firstChart c)) (Icc (-1) 1) :=
    fun x p => (((firstChart c).regular (spine_mem x (abs_le.mpr p))).smoothAt.continuous.comp
      (f := fun x : ℝ => (((x, 0), 0) : Solid)) sc.continuousAt).continuousWithinAt
  constructor
  · exact (isPreconnected_Icc.image _ cp).subset_connectedComponentIn (F := TangleCategory.support m.red)
      ⟨0, by norm_num, rfl⟩
      (image_subset_iff.mpr fun x p => h.axisPoint_mem (.inl ()) x (abs_le.mpr p))
      ⟨z, abs_le.mp sm, rfl⟩
  · intro e
    have eq := (firstChart c).inj (spine_mem z sm) (spine_mem 0 (by norm_num)) e
    exact nz (congrArg axisCoord eq)

lemma alone (h : S ⊆ TangleCategory.support m.red) (f : S.Finite) {x} (i : x ∈ S)
    (solo : ∀ y ∈ S, y ∈ connectedComponentIn (TangleCategory.support m.red) x → y = x) :
    P.checks m S (some x) := by
  have pc := punctured _ o (h i)
  have sub := connectedComponentIn_subset (TangleCategory.support m.red) x
  have move {a b} :=
    invariant_iff (x := a) (y := b) (sdiff_subset.trans sub) pc (fun y => P.checks m (insert y S)
        (some x))
    (fun y j => P.insert_slide h f (sub j.1) (fun n => j.2 (solo y n j.1)) _
      (by simpa using i))
  obtain ⟨J, _, c, g, K, r, t, rfl, rfl⟩ := exists_distinguished_chart o h f i
  have neg := P.collar t (-1/9) (by norm_num) (by norm_num)
  have pos := P.collar t (1/9) (by norm_num) (by norm_num)
  exact pos.2.2 (by norm_num) ((move
    (target t (z := -1/9) (by norm_num) (by norm_num))
    (target t (z:= 1/9) (by norm_num) (by norm_num))).mp (neg.2.1 (by norm_num)))

end ChartPredicate

lemma exists_completePresentation (o : Orientation.Field M) (m : ColoredLink M) :
    ∃ (I : Type) (_ : Finite I) (c : I → Chart o) (w : Frame M),
      CompletePresentation m c w ∧ ∀ (P : ChartPredicate o) (i : I), P.predicate c w (some i) := by
  let core := connectedComponentIn (TangleCategory.support m.red)
  let parts := core '' TangleCategory.support m.red
  have f : parts.Finite := m.compactFramingRed.closedCurve.curveSet.finite
  let := f.fintype
  choose x h e using fun i : parts => (show ∃ x ∈ TangleCategory.support m.red, core x = i.val from i.2)
  have det : Injective (core ∘ x) := fun i j p =>
    Subtype.ext ((e i).symm.trans (p.trans (e j)))
  have hit : Hits m x := fun y j =>
    let i : parts := ⟨_, y, j, rfl⟩
    ⟨i, show x i ∈ core y from (show core (x i) = core y from e i) ▸ mem_connectedComponentIn (h i)⟩
  have stops : DistinctCenters m x := ⟨h, det.of_comp⟩
  obtain ⟨c, w, s⟩ := stops.centeredPresentation o
  exact ⟨_, inferInstance, c, w, s.completePresentation hit, fun P i =>
    (P.test s (some i)).mpr (P.alone (range_subset_iff.mpr h) (finite_range _)
      (mem_range_self i) (by
        rintro _ ⟨j, rfl⟩ k
        exact congrArg x (det (connectedComponentIn_eq k).symm)))⟩

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere
