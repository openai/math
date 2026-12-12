import OAI.Geometry.Skein.FramedFamily.FrameIsotopy
import OAI.Geometry.Skein.PhaseLifting

/-!
Transport of decorations along isotopies by extending collar maps and trivializing the relative
line.
-/

/-! An ambient identification of signatures uses a diffeomorphism of the chamber interior,
cylindrical on a uniform collar, and a gauge identifying the background lines and
restricting to the phase ratio of the feet on that collar. Over a cell all signatures are
identified with the center signature in a piecewise family. -/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily
  OAI.Topology.AffinePlot

variable {k l m : ℕ} {P : OpenManifold k} {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure IsotopyData (P : OpenManifold k) (s : Set P.X)
    (c d : P.X → Background h M)
    (g : P.X → Diffeo (Inner M) (Inner M))
    (f : P.X → Diffeo M.bd M.bd) : Prop where
  src : BackgroundFamilyOn P s c
  tgt : BackgroundFamilyOn P s d
  smoothInterior : ∀ p ∈ s, SmoothDiffeoFamily P (Inner M) (Inner M) s g p
  smoothBoundary : ∀ p ∈ s, SmoothDiffeoFamily P M.bd M.bd s f p
  positive : ∀ p ∈ s, Manifold.Orientation.PreservesOrientation M.inside.orientation M.inside.orientation (g p)
  fixed : ∀ᶠ x in atInfinity M, ∀ p ∈ s, g p x = x
  fixed_bd : ∀ᶠ x in cocompact M.bd.X, ∀ p ∈ s, f p x = x
  collar : ∀ᶠ z in nearBoundary M, ∀ p ∈ s,
    g p (M.body.innerCollar z) = M.body.innerCollar (f p z.1, z.2)
  matchesBoundary : ∀ p ∈ s, pullFrame M.bd (f p) (d p).boundary.points.w = (c p).boundary.points.w

namespace Collar

local notation "J" => Icc (0 : ℝ) 1

structure Cutoff where
  lo : OpenUnit
  hi : OpenUnit
  level : OpenUnit → ℝ
  smooth : ∀ t, SmoothAt openUnitInterval R level t
  mem : ∀ t, level t ∈ J
  one : ∀ t ≤ lo, level t = 1
  zero : ∀ t ≥ hi, level t = 0

lemma exists_cutoff : Nonempty Cutoff := by
  let lo : OpenUnit := ⟨1/3, by norm_num⟩
  let hi : OpenUnit := ⟨2/3, by norm_num⟩
  have ne : lo < hi := by change (1:ℝ)/3 < 2/3; norm_num
  let : T2Space openUnitInterval.X := inferInstanceAs (T2Space OpenUnit)
  let : SecondCountableTopology openUnitInterval.X :=
    inferInstanceAs (SecondCountableTopology OpenUnit)
  obtain ⟨f, s, m, z, o⟩ := bump openUnitInterval (show IsClosed (Ici hi) from isClosed_Ici)
    (show IsClosed (Iic lo) from isClosed_Iic)
    (disjoint_left.mpr fun _ h k => ne.not_ge (le_trans h k))
  exact ⟨lo, hi, f, s, m, fun _ h => (o.filter_mono (nhds_le_nhdsSet h)).eq_of_nhds,
    fun _ h => (z.filter_mono (nhds_le_nhdsSet h)).eq_of_nhds⟩

variable (M) (b : Cutoff)

open scoped Classical in
def extendMap (f : ℝ → Diffeo M.bd M.bd) (x : M.inside.X) : M.inside.X :=
  if h : x ∈ range M.body.innerCollar then
    M.body.innerCollar (f (b.level h.choose.2) h.choose.1, h.choose.2)
  else x

variable {f : ℝ → Diffeo M.bd M.bd} {x : M.inside.X}

lemma extendMap_off_collar (h : x ∉ range M.body.innerCollar) : extendMap M b f x = x :=
  dite_eq_right h

lemma extendMap_apply (z) :
    extendMap M b f (M.body.innerCollar z) =
      M.body.innerCollar (f (b.level z.2) z.1, z.2) := by
  have h := mem_range_self (f := M.body.innerCollar) z
  rw [extendMap, dite_eq_left h, M.innerCollar_embedding.injective h.choose_spec]

lemma extendMap_eq_of_high (e : ∀ x, f 0 x = x) (d : b.hi.val ≤ M.interiorDepth x) :
    extendMap M b f x = x := by
  by_cases m : x ∈ range M.body.innerCollar
  · obtain ⟨⟨y, t⟩, rfl⟩ := m
    rw [M.interiorDepth_innerCollar] at d
    rw [extendMap_apply, b.zero _ d, e]
  · exact extendMap_off_collar M b m

lemma extendMap_inverse : extendMap M b (fun t => (f t).symm) (extendMap M b f x) = x := by
  by_cases m : x ∈ range M.body.innerCollar
  · obtain ⟨z, rfl⟩ := m
    simp [extendMap_apply]
  · rw [extendMap_off_collar M b m, extendMap_off_collar M b m]

variable {s : Set P.X} {g : P.X × ℝ → Diffeo M.bd M.bd} {p : P.X}

lemma smooth_extendMap (flex : ∀ z ∈ s ×ˢ J, SmoothDiffeoFamily (P.prod R) M.bd M.bd (s ×ˢ J) g z)
    (start : ∀ p x, g (p, 0) x = x) (m : p ∈ s) :
    SmoothGermWithin (P.prod (Inner M)) (Inner M)
      (fun y => extendMap M b (curry g y.1) y.2)
      (Prod.fst ⁻¹' s) (p, x) := by
  by_cases d : b.hi.val < M.interiorDepth x
  · refine smoothAt_snd.smoothGermWithin.congr ?_
    have n : ∀ᶠ y in 𝓝 x, b.hi.val ≤ M.interiorDepth y :=
      M.interiorDepth_continuous.continuousAt.eventually (le_mem_nhds d)
    filter_upwards [continuousWithinAt_snd.eventually n] with y m
    exact (extendMap_eq_of_high M b (start y.1) m).symm
  obtain ⟨a, t, rfl⟩ := M.interiorDepth_low ((not_lt.mp d).trans_lt b.hi.prop.2)
  have h := strip_here M (a, t)
  let i (y : P.X × M.inside.X) := h.inv y.2
  let z := (p, M.body.innerCollar (a, t))
  have si : SmoothAt (P.prod (Inner M)) (CollarDomain M) i z :=
    h.localDiffeoAt_inv.smoothAt.comp smoothAt_snd
  let r (y : P.X × M.inside.X) := (y.1, b.level (i y).2)
  have sr : SmoothAt (P.prod (Inner M)) (P.prod R) r z :=
    smoothAt_fst.pair ((b.smooth _).comp si.snd)
  have app : SmoothGermWithin (P.prod (Inner M)) M.bd (fun y => g (r y) (i y).1)
      (Prod.fst ⁻¹' s) z :=
    SmoothDiffeoFamily.act (C := P.prod (Inner M)) (P := P.prod R) (f := r) (v := fun y => (i y).1)
      (flex (r z) ⟨m, b.mem _⟩) sr.smoothGermWithin si.fst.smoothGermWithin m
      (eventually_of_mem self_mem_nhdsWithin fun _ hy => And.intro hy (b.mem _))
  refine ((strip_here M _).smoothAt.compOn (A := P.prod (Inner M)) (x := z) (s := Prod.fst ⁻¹' s)
    (f := fun y => (g (r y) (i y).1, (i y).2)) (app.pair si.snd.smoothGermWithin) m).congr ?_
  filter_upwards [continuousWithinAt_snd.eventually h.right] with y e
  exact (extendMap_apply M b (f := curry g y.1) (i y)).symm.trans (congrArg _ e)

def extendHomeomorph (f : ℝ → Diffeo M.bd M.bd) : Diffeo (Inner M) (Inner M) :=
  diffeoOrId _ (extendMap M b f)

lemma extendHomeomorph_eq (flex : ∀ z ∈ s ×ˢ J, SmoothDiffeoFamily (P.prod R) M.bd M.bd
      (s ×ˢ J) g z)
    (start : ∀ p x, g (p, 0) x = x) (m : p ∈ s) :
    extendHomeomorph M b (curry g p) x = extendMap M b (curry g p) x := by
  have h (w : P.X × ℝ → Diffeo M.bd M.bd)
      (fw : ∀ z ∈ s ×ˢ J, SmoothDiffeoFamily (P.prod R) M.bd M.bd (s ×ˢ J) w z)
      (sw : ∀ p x, w (p, 0) x = x) :
      (Inner M).atlas.SmoothMap (Inner M).atlas (extendMap M b (curry w p)) :=
    SmoothAt.global fun _ => (smooth_extendMap M b fw sw m).slice m
  exact diffeoOrId_eq
    ⟨{ toFun := _
       invFun := extendMap M b (fun t => (g (p, t)).symm)
       left_inv := fun _ => extendMap_inverse _ _
       right_inv := fun _ => extendMap_inverse _ _ (f := fun t => (g (p, t)).symm)
       contMDiff_toFun := h g flex start
       contMDiff_invFun := h (fun y => (g y).symm) (fun _ i => (flex _ i).symm i)
         (fun _ _ => fixed_inv _ (start _ _)) }, fun _ => rfl⟩ _

lemma extendHomeomorph_flex (flex : ∀ z ∈ s ×ˢ J, SmoothDiffeoFamily (P.prod R) M.bd M.bd
      (s ×ˢ J) g z)
    (start : ∀ p x, g (p, 0) x = x) (m : p ∈ s) :
    SmoothDiffeoFamily P (Inner M) (Inner M) s (fun q => extendHomeomorph M b (curry g q)) p :=
  fun _ => (smooth_extendMap M b flex start m).congr
    (eventually_of_mem self_mem_nhdsWithin fun _ i => (extendHomeomorph_eq M b flex start i).symm)

lemma extendHomeomorph_id (e : ∀ t x, f t x = x) : extendHomeomorph M b f x = x := by
  refine diffeoOrId_fixed ?_
  by_cases k : x ∈ range M.body.innerCollar
  · obtain ⟨z, rfl⟩ := k
    rw [extendMap_apply, e]
  · exact extendMap_off_collar M b k

lemma extendHomeomorph_positive (e : ∀ x, f 0 x = x) :
    Manifold.Orientation.PreservesOrientation M.inside.orientation M.inside.orientation
      (extendHomeomorph M b f) := by
  have pos x (d : b.hi.val < M.interiorDepth x) :
      Manifold.Orientation.PreservesOrientationAt M.inside.orientation M.inside.orientation (extendHomeomorph M b f) x :=
    ((Manifold.Orientation.PreservesOrientation.identity _).pointwise _).germ ((M.interiorDepth_continuous.continuousAt.eventually
      (le_mem_nhds d)).mono fun _ k => (diffeoOrId_fixed (extendMap_eq_of_high M b e k)).symm)
  refine Manifold.Orientation.positive_of fun x => ?_
  by_cases d : b.hi.val < M.interiorDepth x
  · exact pos x d
  obtain ⟨a, t, rfl⟩ := M.interiorDepth_low ((not_lt.mp d).trans_lt b.hi.prop.2)
  obtain ⟨t', gt, lt⟩ := exists_between b.hi.prop.2
  let u : OpenUnit := ⟨t', b.hi.prop.1.trans gt, lt⟩
  have : PreconnectedSpace OpenUnit := Subtype.preconnectedSpace isPreconnected_Ioo
  have co : Continuous (fun t : OpenUnit => M.body.innerCollar (a, t)) :=
    M.innerCollar_embedding.continuous.comp (continuous_const.prodMk continuous_id)
  exact (pos (M.body.innerCollar (a, u)) (by rw [M.interiorDepth_innerCollar]; exact gt)).extend
    (isPreconnected_range co) (fun _ _ => localDiffeoAt_diffeo _ _) ⟨u, rfl⟩ ⟨t, rfl⟩

lemma extendHomeomorph_atInfinity {L : Set M.bd.X} (c : IsCompact L)
    (start : ∀ p x, g (p, 0) x = x) (fixed : ∀ z, ∀ x ∉ L, g z x = x) :
    ∀ᶠ x in atInfinity M, ∀ p, extendHomeomorph M b (curry g p) x = x := by
  refine (eventually_atInfinity M _).mpr ⟨_,
    (c.prod (half_compact (toHalf b.hi))).image M.body.collar.emb.continuous,
    fun x hx p => diffeoOrId_fixed ?_⟩
  by_cases d : b.hi.val ≤ M.interiorDepth x
  · exact extendMap_eq_of_high M b (start p) d
  obtain ⟨a, t, rfl⟩ := M.interiorDepth_low ((not_le.mp d).trans b.hi.prop.2)
  rw [M.interiorDepth_innerCollar] at d
  have n : a ∉ L := fun m =>
    hx ⟨(a, toHalf t), ⟨m, (not_le.mp d).le⟩, (M.interiorInclusion_innerCollar a t).symm⟩
  rw [extendMap_apply]
  exact congrArg (fun x => M.body.innerCollar (x, t)) (fixed _ _ n)

end Collar

open Collar in
theorem isotopyData_cell {s : Set E} (hs : Cell s) {d : E → Background h M}
    (hd : ∀ᶠ p in cover s, BackgroundFamilyOn (vec E) p.v d)
    {center} (m : center ∈ s) :
    ∃ g : E → Diffeo (Inner M) (Inner M), ∃ f : E → Diffeo M.bd M.bd,
      (∀ x, g center x = x) ∧ (∀ x, f center x = x) ∧
      ∀ᶠ p in cover s,
        IsotopyData (vec E) p.v (fun _ => d center) d g f := by
  let : T2Space M.bd.X := M.orientedBoundary.hausdorff
  let : SecondCountableTopology M.bd.X := M.orientedBoundary.secondCountable
  obtain ⟨L, c, r, h⟩ := familyIsotopy (A := M.bd) (w := fun q => (d q).boundary.points.w) hs
    (hd.mono fun _ h => h.boundary.spots) m
  obtain ⟨b⟩ := exists_cutoff
  refine ⟨fun q => extendHomeomorph M b (curry r q), fun q => r (q, 1),
    fun _ => extendHomeomorph_id M b h.base, h.base 1, ?_⟩
  filter_upwards [hd, h.smoothDiffeoFamily] with p hd fl
  refine
    ⟨.const _, hd,
     fun q m => extendHomeomorph_flex M b fl h.start m,
     ?_, fun q _ => extendHomeomorph_positive M b (h.start q),
     (extendHomeomorph_atInfinity (P := vec E) M b c h.start h.fixed).mono fun _ e q _ => e q,
     eventually_of_mem c.compl_mem_cocompact fun _ hx _ _ => h.fixed _ _ hx,
     ?_, fun q m => h.stop q (p.sub m)⟩
  · intro q m
    have t : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    exact SmoothDiffeoFamily.reparam (C := vec E) (P := (vec E).prod R) (t := p.v) (x := q)
      (f := fun y => (y, (1 : ℝ))) (fl _ ⟨m, t⟩) (smoothAt_id.pair (smoothAt_const _)).smoothGermWithin m
      (eventually_of_mem self_mem_nhdsWithin fun _ my => And.intro my t)
  · refine ⟨b.lo, fun z mz q m => ?_⟩
    rw [extendHomeomorph_eq M b fl h.start m, extendMap_apply, b.one _ mz.le]
    rfl

/-- Phase ratio induced at feet. -/
def boundaryGauge (c d : Background h M) (f : Diffeo M.bd M.bd) (x) :=
  d.boundary.phase (f x) / c.boundary.phase x

structure GaugedIsotopy (P : OpenManifold k) (s : Set P.X)
    (c d : P.X → Background h M)
    (g : P.X → Diffeo (Inner M) (Inner M))
    (f : P.X → Diffeo M.bd M.bd)
    (u : P.X → M.inside.X → Circle) : Prop extends IsotopyData P s c d g f where
  gauge : GaugeOn h (fun z => (c z.1).phases z.2)
    (fun z => (d z.1).phases (g z.1 z.2)) (uncurry u) (Prod.fst ⁻¹' s)
  trivialAtInfinity : ∀ᶠ x in atInfinity M, ∀ p ∈ s, u p x = 1
  collarGauge : ∀ᶠ z in nearBoundary M, ∀ p ∈ s, u p (M.body.innerCollar z) = boundaryGauge (c p) (d p) (f p) z.1

lemma nearBoundary_down {n : ℕ} {M : Manifold.Collars.CollaredPiece n}
    {q : M.bd.X × OpenUnit → Prop}
    (e : ∀ᶠ z in nearBoundary M, q z) :
    ∀ᶠ z in nearBoundary M, ∀ x, q (x, z.2) :=
  let ⟨_, h⟩ := e
  ⟨_, fun _ i _ => h _ i⟩

abbrev boundaryGaugeFamily {X : Type} (c d : X → Background h M) (f : X → Diffeo M.bd M.bd) :=
  fun p => boundaryGauge (c p) (d p) (f p)

abbrev relativeLine {X : Type} [TopologicalSpace X]
    (c d : X → Background h M) (g : X → Diffeo (Inner M) (Inner M)) :=
  line (fun z : X × M.inside.X => (d z.1).phases (g z.1 z.2)) /
  line (fun z : X × M.inside.X => (c z.1).phases z.2)

namespace IsotopyData
variable {s : Set P.X} {c d : P.X → Background h M}
    {g : P.X → Diffeo (Inner M) (Inner M)} {f : P.X → Diffeo M.bd M.bd}

lemma boundaryGauge (w : IsotopyData P s c d g f) :
    GaugeOn h (fun z => (c z.1).boundary.phases z.2) (fun z => (d z.1).boundary.phases (f z.1 z.2))
      (uncurry (boundaryGaugeFamily c d f)) (Prod.fst ⁻¹' s) := by
  let F (z : P.X × M.bd.X) := f z.1 z.2
  let pen q := makeField (c q).boundary.points.w (fun x => (d q).boundary.phase (f q x))
  have hg : CompatibleFamily h P M.bd s (fun q x => (d q).boundary.phases (f q x)) pen := by
    intro z m
    have ht := w.tgt.boundary.compatible («over» F z) m
    have h0 : FamilyCompatibleAt h P M.bd s (fun q x => (d q).boundary.phases (f q x))
        (familyGaugePull M.bd F 1 (fun q => (d q).boundary.field)) (Prod.fst ⁻¹' s) z :=
      ht.pull (area m) (w.smoothBoundary _ m z.2) self_mem_nhdsWithin .refl
        (fun e => (ht.regularFrame.surjective m e).comp (localDiffeoAt_diffeo (f z.1) z.2).bij.2)
    refine h0.congr_sep (area m) .rfl
      (eventually_of_mem self_mem_nhdsWithin fun _ m => congrFun (w.matchesBoundary _ m) _) ?_
    exact Eventually.of_forall fun y => div_one _
  exact gauge_compatibleFamily w.src.boundary.compatible hg rfl

lemma boundaryGauge_trivialAtInfinity (w : IsotopyData P s c d g f) :
    ∀ᶠ x in cocompact M.bd.X, ∀ p ∈ s, boundaryGaugeFamily c d f p x = 1 := by
  filter_upwards [w.fixed_bd, w.src.boundary.trivialAtInfinity,
      w.tgt.boundary.trivialAtInfinity] with x e c₀ d₀ p m
  have hc : (c p).boundary.phase x = 1 := congrArg Fiber.phase (c₀ p m).2
  have hd : (d p).boundary.phase x = 1 := congrArg Fiber.phase (d₀ p m).2
  rw [boundaryGaugeFamily, PhasedTangle.boundaryGauge, e p m, hc, hd, div_one]

lemma locallyTrivial (w : IsotopyData P s c d g f) :
    (relativeLine c d g).LocallyTrivialOn (Prod.fst ⁻¹' s) := by
  have ct : ContinuousOn (fun z : P.X × M.inside.X => (z.1, g z.1 z.2))
      (Prod.fst ⁻¹' s) :=
    fun z m => continuousWithinAt_fst.prodMk ((w.smoothInterior _ m z.2).continuous m)
  exact (w.tgt.regularBackground.comp ct (fun _ => id)).reg.locallyTrivial.div
    w.src.regularBackground.reg.locallyTrivial

lemma interiorGauge (w : IsotopyData P s c d g f)
    {u : P.X × M.inside.X → Circle} (hu : PhaseTail s (boundaryGaugeFamily c d f) u) :
    ∀ᶠ x in cocompact M.inside.X, ∀ p ∈ s,
      GaugeAt h (fun z => (c z.1).phases z.2) (fun z => (d z.1).phases (g z.1 z.2))
        u (Prod.fst ⁻¹' s) (p, x) := by
  apply off_compact M
  · have ev : ∀ᶠ x in atInfinity M, ∀ p ∈ s,
        (c p).phases x = (d p).phases (g p x) ∧ 1 = u (p, x) := by
      filter_upwards [w.src.trivialAtInfinity, w.tgt.trivialAtInfinity, w.fixed, hu.atInfinity_one]
        with x l r e t p m
      exact ⟨by rw [e p m, l p m, r p m], (t p m).symm⟩
    filter_upwards [near_atInfinity ev] with x e p m
    have eq : ∀ᶠ z in fiberNhds s (p, x),
        (c z.1).phases z.2 = (d z.1).phases (g z.1 z.2) ∧ 1 = u z := by
      filter_upwards [self_mem_nhdsWithin, continuousWithinAt_snd.eventually e] with z m e
      exact e _ m
    exact GaugeAt.refl.congr m .rfl (eq.mono fun _ => And.left)
      (eq.mono fun _ => And.right)
  · have ev : ∀ᶠ z in nearBoundary M, ∀ p ∈ s,
        (c p).boundary.phases z.1 = (c p).phases (M.body.innerCollar z) ∧
        (d p).boundary.phases (f p z.1) = (d p).phases (g p (M.body.innerCollar z)) ∧
        boundaryGaugeFamily c d f p z.1 = u (p, M.body.innerCollar z) := by
      filter_upwards [w.src.collar, nearBoundary_down w.tgt.collar, w.collar, hu.collar]
        with z l r e t p m
      rw [e p m]
      exact ⟨(l p m).symm, (r _ p m).symm, (t p m).symm⟩
    filter_upwards [near_nearBoundary ev] with z e p m
    have i := strip_here M z
    let F (y : P.X × M.inside.X) := (y.1, (i.inv y.2).1)
    have ti : Tendsto (fun y => i.inv y.2) (fiberNhds s (p, M.body.innerCollar z)) (𝓝 z) := by
      have t := i.localDiffeoAt_inv.continuous.tendsto
      rw [i.at_inv] at t
      exact t.comp continuousWithinAt_snd
    have tf :
        Tendsto F (fiberNhds s (p, M.body.innerCollar z))
          (fiberNhds s (F (p, M.body.innerCollar z))) :=
      (continuousWithinAt_fst.prodMk
        ((i.localDiffeoAt_inv.continuous.comp (f := Prod.snd) (x := (p, M.body.innerCollar z))
          continuousAt_snd).fst.continuousWithinAt)).tendsto_nhdsWithin
            (s := Prod.fst ⁻¹' s) (t := Prod.fst ⁻¹' s) (fun _ => id)
    have eq : ∀ᶠ y in fiberNhds s (p, M.body.innerCollar z),
        (c y.1).boundary.phases (F y).2 = (c y.1).phases y.2 ∧
        (d y.1).boundary.phases (f y.1 (F y).2) = (d y.1).phases (g y.1 y.2) ∧
        boundaryGaugeFamily c d f y.1 (F y).2 = u y := by
      filter_upwards [self_mem_nhdsWithin, ti.eventually e,
        continuousWithinAt_snd.eventually i.right] with y m e r
      have e' := e y.1 m
      change M.body.innerCollar (i.inv y.2) = y.2 at r
      rw [r] at e'
      exact e'
    exact ((w.boundaryGauge.loc (show F (p, M.body.innerCollar z) ∈ _ from m)).comp tf).congr m
      (eq.mono fun _ => And.left)
      (eq.mono fun _ h => h.2.1)
      (eq.mono fun _ h => h.2.2)

lemma unphasedIsotopy (hb : h = .bare) (w : IsotopyData P s c d g f) :
    GaugedIsotopy P s c d g f 1 :=
  { w with
    gauge := ⟨fun _ _ _ => rfl, fun l => by rw [hb] at l; cases l⟩
    trivialAtInfinity := Eventually.of_forall fun _ _ _ => rfl
    collarGauge := Eventually.of_forall fun _ _ m =>
      (w.boundaryGauge.unphased hb (show (_, _) ∈ _ from m)).symm }

end IsotopyData

theorem lift_isotopy {s : Set E} (hs : Cell s)
    {c d : E → Background h M}
    {g : E → Diffeo (Inner M) (Inner M)} {f : E → Diffeo M.bd M.bd}
    (w : ∀ᶠ p in cover s, IsotopyData (vec E) p.v c d g f)
    {center} (m : center ∈ s)
    (cd : c center = d center) (gc : ∀ x, g center x = x) (fc : ∀ x, f center x = x) :
    ∃ u, u center = 1 ∧ ∀ᶠ p in cover s, GaugedIsotopy (vec E) p.v c d g f u := by
  cases h
  · exact ⟨1, rfl, w.mono fun _ h => h.unphasedIsotopy rfl⟩
  let := locallyCompact (Inner M)
  let : T2Space (Inner M).X := M.inside.hausdorff
  let : SecondCountableTopology (Inner M).X := M.inside.secondCountable
  have hwall : ∀ᶠ x in cocompact M.bd.X, ∀ p ∈ s, boundaryGaugeFamily c d f p x = 1 :=
    cover_tail hs (w.mono fun _ h => h.boundaryGauge_trivialAtInfinity)
  obtain ⟨a, ha⟩ := PhaseTail.exists hwall
  have hb (p : Piece s) (hp : IsotopyData (vec E) p.v c d g f) :
      BundleAtInfinity (relativeLine c d g) a p.v :=
    BundleAtInfinity.of_tail hp.locallyTrivial
      ((hp.interiorGauge (ha.mono p.sub)).mono fun _ h _ m => (h _ m).phased rfl)
  have seed : Matches ((relativeLine c d g).pull (Prod.mk center)) (a ∘ Prod.mk center) 1 := by
    constructor
    · have ct : Continuous (Prod.mk center : M.inside.X → E × M.inside.X) :=
        continuous_const.prodMk continuous_id
      rw [relativeLine, Line.pull_div ct,
        ← Line.eqOn_univ.mp (line_comp _ ct.continuousOn),
        ← Line.eqOn_univ.mp (line_comp _ ct.continuousOn)]
      simp only [Function.comp_def, gc, cd, div_self']
      exact Line.has_one.mpr continuous_const
    · apply off_compact M
      · exact ha.atInfinity_one.mono fun _ h => (h center m).symm
      · filter_upwards [ha.collar] with z h
        change 1 = a (center, _)
        rw [h center m, boundaryGaugeFamily, boundaryGauge, fc, cd, div_self']
  obtain ⟨u, hu, t, e⟩ := patch_lines hs w (L := fun _ => relativeLine c d g)
    hb (fun _ _ _ _ => .refl _ _) ⟨center, m⟩ (· = 1)
    (fun _ _ _ => .inl ⟨1, seed, rfl⟩)
  have tail := ha.congr t
  refine ⟨curry u, e, w.mono fun p hp =>
    ⟨hp,⟨by simp,fun _ => hu p hp⟩,(tail.mono p.sub).atInfinity_one,(tail.mono p.sub).collar⟩⟩

def inverseGauge {A : OpenManifold k} (g : Diffeo A A) (u : A.X → Circle) (x : A.X) :=
  (u (g.symm x))⁻¹

namespace GaugedIsotopy

variable {s : Set P.X} {c d : P.X → Background h M}
    {g : P.X → Diffeo (Inner M) (Inner M)} {f : P.X → Diffeo M.bd M.bd}
    {u : P.X → M.inside.X → Circle}

lemma forget (w : GaugedIsotopy P s c d g f u) :
    GaugedIsotopy P s (fun p => (c p).forget) (fun p => (d p).forget) g f 1 := by
  apply IsotopyData.unphasedIsotopy rfl
  exact ⟨w.src.forget, w.tgt.forget, w.smoothInterior, w.smoothBoundary, w.positive, w.fixed,
      w.fixed_bd, w.collar, w.matchesBoundary⟩

lemma symm (w : GaugedIsotopy P s c d g f u) :
    GaugedIsotopy P s d c (fun p => (g p).symm) (fun p => (f p).symm)
      (fun p => inverseGauge (g p) (u p)) := by
  have e : ∀ᶠ z in nearBoundary M, ∀ p ∈ s,
      (g p).symm (M.body.innerCollar z) = M.body.innerCollar ((f p).symm z.1, z.2) := by
    filter_upwards [nearBoundary_down w.collar] with z col p m
    have inj : Injective (g p) := (g p).injective
    apply inj
    rw [col _ p m, (f p).apply_symm_apply, (g p).apply_symm_apply]
  refine ⟨⟨w.tgt, w.src, fun p m => (w.smoothInterior p m).symm m,
    fun p m => (w.smoothBoundary p m).symm m,
    fun p m => (w.positive p m).inverse (g p).symm_apply_apply (g p).surjective,
    w.fixed.mono (fun _ h _ m => fixed_inv _ (h _ m)),
    w.fixed_bd.mono (fun _ h _ m => fixed_inv _ (h _ m)),
    e, fun _ m => pullFrame_inv (w.matchesBoundary _ m)⟩, ?_, ?_, ?_⟩
  · have ct : ContinuousOn (fun z => (z.1, (g z.1).symm z.2)) (Prod.fst ⁻¹' s) :=
      fun z m => continuousWithinAt_fst.prodMk (((w.smoothInterior _ m).symm m z.2).continuous m)
    refine (w.gauge.inv.comp ct (fun _ => id)).congr ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    exact fun _ _ => congrArg _ ((g _).apply_symm_apply _)
  · filter_upwards [w.trivialAtInfinity, w.fixed] with x h k p m
    rw [inverseGauge, fixed_inv _ (k _ m), h _ m, inv_one]
  · filter_upwards [nearBoundary_down w.collarGauge, e] with z h k p m
    rw [inverseGauge, k p m, h _ p m, boundaryGauge, boundaryGauge, (f p).apply_symm_apply, inv_div]

lemma reparam (w : GaugedIsotopy P s c d g f u) {Q : OpenManifold l} {t : Set Q.X} {r : Q.X → P.X}
    (hr : SmoothChangeOn Q P t s r) : GaugedIsotopy Q t (c ∘ r) (d ∘ r) (g ∘ r) (f ∘ r)
      (u ∘ r) where
  src := w.src.reparam hr
  tgt := w.tgt.reparam hr
  smoothInterior _ m := (w.smoothInterior _ (hr.maps m)).reparam (hr.smooth _ m) m (hr.near _)
  smoothBoundary _ m := (w.smoothBoundary _ (hr.maps m)).reparam (hr.smooth _ m) m (hr.near _)
  positive _ m := w.positive _ (hr.maps m)
  fixed := w.fixed.mono fun _ e _ m => e _ (hr.maps m)
  fixed_bd := w.fixed_bd.mono fun _ e _ m => e _ (hr.maps m)
  collar := w.collar.mono fun _ e _ m => e _ (hr.maps m)
  matchesBoundary _ m := w.matchesBoundary _ (hr.maps m)
  gauge := w.gauge.comp (hr.crossing (Inner M)).cts (hr.crossing (Inner M)).maps
  trivialAtInfinity := w.trivialAtInfinity.mono fun _ e _ m => e _ (hr.maps m)
  collarGauge := w.collarGauge.mono fun _ e _ m => e _ (hr.maps m)

end GaugedIsotopy

abbrev SingleGaugedIsotopy (c d : Background h M)
    (g : Diffeo (Inner M) (Inner M)) (f : Diffeo M.bd M.bd)
    (u : M.inside.X → Circle) :=
  GaugedIsotopy R univ (fun _ => c) (fun _ => d) (fun _ => g) (fun _ => f) (fun _ => u)

lemma GaugedIsotopy.one {s : Set P.X} {c d : P.X → Background h M}
    {g : P.X → Diffeo (Inner M) (Inner M)} {f : P.X → Diffeo M.bd M.bd}
    {u : P.X → M.inside.X → Circle}
    (w : GaugedIsotopy P s c d g f u) {p} (m : p ∈ s) :
    SingleGaugedIsotopy (c p) (d p) (g p) (f p) (u p) :=
  w.reparam (Q := R) (t := univ) (.const _ m)

namespace GaugedIsotopy

variable {s : Set P.X} {c d : P.X → Background h M}
    {g : P.X → Diffeo (Inner M) (Inner M)} {f : P.X → Diffeo M.bd M.bd}
    {u : P.X → M.inside.X → Circle}
    {a : ∀ p, DecoratedTangle (d p)}

lemma pull_compatible (w : GaugedIsotopy P s c d g f u) (ha : DecoratedTangleFamilyOn P s a) :
    CompatibleFamily h P (Inner M) s (fun p => (c p).phases)
      (fun p => gaugePull (Inner M) (g p) (u p) (a p).field) :=
  fun z m =>
    let h := ha.compatible («over» (fun y => g y.1 y.2) z) m
    h.pull (G := uncurry u) (area m) (w.smoothInterior _ m z.2) self_mem_nhdsWithin
      (w.gauge.loc m)
      (fun e => (h.regularFrame.surjective m e).comp (localDiffeoAt_diffeo (g z.1) z.2).bij.2)

lemma pull_trivialAtInfinity (w : GaugedIsotopy P s c d g f u)
    (ha : DecoratedTangleFamilyOn P s a) :
    ∀ᶠ x in atInfinity M, ∀ p ∈ s, gaugePull (Inner M) (g p) (u p) (a p).field x = 0 := by
  filter_upwards [w.fixed, w.trivialAtInfinity, ha.trivialAtInfinity] with x ex ux ax p m
  calc
    _ = gaugePull (Inner M) (g p) 1 (a p).field x := gaugePull_germ _ .rfl (ux p m)
    _ = gaugePull (Inner M) (g p) 1 0 x := gaugePull_mono (by rw [ex p m]; exact ax p m)
    _ = 0 := congrFun (gaugePull_zero _) x

lemma gaugePull_foot (w : GaugedIsotopy P s c d g f u) {p} (m : p ∈ s) :
    gaugePull M.bd (f p) (boundaryGaugeFamily c d f p) (d p).boundary.field =
      (c p).boundary.field := by
  refine Field.ext (w.matchesBoundary _ m) (funext fun x => ?_)
  exact div_div_cancel _ _

lemma pull_collar (w : GaugedIsotopy P s c d g f u) (ha : DecoratedTangleFamilyOn P s a) :
    ∀ᶠ z in nearBoundary M, ∀ p ∈ s,
      MatchesBoundary M (c p).boundary.field (gaugePull (Inner M) (g p) (u p) (a p).field) z := by
  filter_upwards [near_nearBoundary w.collar, w.collarGauge, nearBoundary_down ha.collar]
    with z germ head col p m
  let i (y : (CollarDomain M).X) : (CollarDomain M).X := (f p y.1, y.2)
  let v := boundaryGaugeFamily c d f p ∘ (Prod.fst : M.bd.X × OpenUnit → M.bd.X)
  have sf := (localDiffeoAt_diffeo (f p) z.1).smoothAt
  have si : SmoothAt (CollarDomain M) (CollarDomain M) i z :=
    (sf.comp smoothAt_fst).pair smoothAt_snd
  rw [MatchesBoundary, gaugePull_comp (strip_here M z).smoothAt (localDiffeoAt_diffeo
        (g p) _).smoothAt]
  calc
    _ = gaugePull (CollarDomain M) i v (gaugePull (CollarDomain M) M.body.innerCollar 1 (a p).field) z := by
      rw [gaugePull_comp si (strip_here M _).smoothAt]
      refine gaugePull_germ _ (germ.mono fun _ e => e p m) ?_
      change u p (M.body.innerCollar z) * 1 = 1 * boundaryGauge _ _ _ _
      rw [mul_one, one_mul, head p m]
    _ = gaugePull (CollarDomain M) i v (gaugePull (CollarDomain M) Prod.fst 1 (d p).boundary.field) z :=
      gaugePull_mono (col _ p m)
    _ = _ := by
      rw [gaugePull_comp si smoothAt_fst, ← w.gaugePull_foot m, gaugePull_comp smoothAt_fst sf]
      refine gaugePull_germ _ .rfl ?_
      exact mul_comm _ _

end GaugedIsotopy

namespace SingleGaugedIsotopy

variable {c d : Background h M} {g : Diffeo (Inner M) (Inner M)}
    {f : Diffeo M.bd M.bd} {u : M.inside.X → Circle}

def pull (w : SingleGaugedIsotopy c d g f u) (a : DecoratedTangle d) : DecoratedTangle c :=
  realize (a := gaugePull (Inner M) g u a.field)
    (fun x => (w.pull_compatible (.const a) (0, x) trivial).fiberwise trivial
      (Eventually.of_forall fun _ => trivial))
    ((w.pull_trivialAtInfinity (.const a)).mono fun _ e => e 0 trivial)
    ((w.pull_collar (.const a)).mono fun _ e => e 0 trivial)

def push (w : SingleGaugedIsotopy c d g f u) (a : DecoratedTangle c) : DecoratedTangle d :=
  pull w.symm a

lemma read (w : SingleGaugedIsotopy c d g f u) (a : DecoratedTangle c) :
    gaugePull (Inner M) g u (w.push a).field = a.field :=
  funext fun x =>
    (gaugePull_inverse (i := ⇑g.symm) (localDiffeoAt_diffeo g x)
      (Eventually.of_forall g.symm_apply_apply)).mpr rfl

def insertion (w : SingleGaugedIsotopy c d g f u) : Insertion (fun _ : Unit => c) d where
  placements _ := ⟨g, w.positive 0 trivial, g.injective⟩
  disjoint_ranges := fun _ _ h => (h rfl).elim
  insertRaw a := (SingleGaugedIsotopy.push w.forget (unphasedDecoratedTangle _ (a ()))).tangle
  pull_insertRaw a _ := congrArg Field.frame (read w.forget (unphasedDecoratedTangle _ (a ())))
  insertRaw_eq_off _ _ _ m := (m (mem_iUnion.mpr ⟨(), g.surjective _⟩)).elim
  gauges _ := u
  gaugeOn _ := w.gauge.comp (f := Prod.mk 0)
    (continuousOn_const.prodMk continuousOn_id) (fun _ _ => trivial)
  insert a := w.push (a ())
  underlying_insert _ := tangle_ext rfl
  pull_insert a _ := w.read (a ())
  insert_eq_off _ _ _ m := (m (mem_iUnion.mpr ⟨(), g.surjective _⟩)).elim

end SingleGaugedIsotopy

namespace GaugedIsotopy

variable {s : Set P.X} {c d : P.X → Background h M}
    {g : P.X → Diffeo (Inner M) (Inner M)} {f : P.X → Diffeo M.bd M.bd}
    {u : P.X → M.inside.X → Circle}
    {a : ∀ p, DecoratedTangle (d p)}

lemma pullFamilyOn (w : GaugedIsotopy P s c d g f u)
    (b : ∀ p, SingleGaugedIsotopy (c p) (d p) (g p) (f p) (u p))
      (ha : DecoratedTangleFamilyOn P s a) :
    DecoratedTangleFamilyOn P s (fun p => (b p).pull (a p)) :=
  ⟨w.src, w.pull_compatible ha, w.pull_trivialAtInfinity ha, w.pull_collar ha⟩

lemma insertionFamilyOn (w : GaugedIsotopy P s c d g f u)
    (b : ∀ p, SingleGaugedIsotopy (c p) (d p) (g p) (f p) (u p)) :
    InsertionFamilyOn P s (fun p => (b p).insertion) where
  dom _ := w.src
  cod := w.tgt
  smooth _ z m := w.smoothInterior _ m z.2
  gauge _ := w.gauge
  insertRaw_familyOn := by
    intro _ Q _ t r hr _ a ha
    have hb :
        DecoratedTangleFamilyOn Q t (fun p => unphasedDecoratedTangle (c (r p)).forget (a p ())) :=
      .of_unphased (ha ())
    exact ((w.reparam hr).forget.symm.pullFamilyOn (fun p => (b (r p)).forget.symm) hb).undecorated
  insert_familyOn := by
    intro _ _ _ _ r hr _ _ ha
    exact (w.reparam hr).symm.pullFamilyOn (fun p => (b (r p)).symm) (ha ())

end GaugedIsotopy

theorem splitUnit : InputPartition (fun _ : Unit => (id : Unit → Unit)) :=
  ⟨by rintro ⟨_, _⟩ ⟨_, _⟩ _; rfl, fun _ => ⟨⟨(), ()⟩, rfl⟩⟩

namespace SingleGaugedIsotopy

variable {c d : Background h M} {g : Diffeo (Inner M) (Inner M)}
    {f : Diffeo M.bd M.bd} {u : M.inside.X → Circle}

def backInsertion (w : SingleGaugedIsotopy c d g f u) := insertion w.symm

lemma left (w : SingleGaugedIsotopy c d g f u) :
    w.backInsertion.subst (fun _ : Unit => c) splitUnit (fun _ => w.insertion) =
      Insertion.unit _ () := by
  apply Insertion.eq_unit
  · rw [w.backInsertion.placements_subst (fun _ : Unit => c) splitUnit _ () ()]
    exact funext g.symm_apply_apply
  · rw [w.backInsertion.gauges_subst (fun _ : Unit => c) splitUnit _ () ()]
    funext x
    change (u (g.symm (g x)))⁻¹ * u x = 1
    rw [g.symm_apply_apply, inv_mul_cancel]

lemma right (w : SingleGaugedIsotopy c d g f u) :
    w.insertion.subst (fun _ : Unit => d) splitUnit (fun _ => w.backInsertion) =
      Insertion.unit _ () := by
  apply Insertion.eq_unit
  · rw [w.insertion.placements_subst (fun _ : Unit => d) splitUnit _ () ()]
    exact funext g.apply_symm_apply
  · rw [w.insertion.gauges_subst (fun _ : Unit => d) splitUnit _ () ()]
    funext x
    exact mul_inv_cancel (u _)

end SingleGaugedIsotopy

variable {s : Set E}

theorem BackgroundPlot.trivialize {d : s → Background h M}
    (hd : BackgroundPlot d) (hs : Cell s) (o : s) :
    ∃ F : ∀ p, Insertion (fun _ : Unit => d o) (d p),
    ∃ G : ∀ p, Insertion (fun _ : Unit => d p) (d o),
      InsertionPlot F ∧ InsertionPlot G ∧ F o = Insertion.unit _ () ∧ G o = Insertion.unit _ () ∧
      ∀ p,
        (G p).subst (fun _ : Unit => d o) splitUnit (fun _ => F p) = Insertion.unit _ () ∧
        (F p).subst (fun _ : Unit => d p) splitUnit (fun _ => G p) = Insertion.unit _ () := by
  obtain ⟨ρ, hρ⟩ := exists_retract (show s.Nonempty from ⟨_, o.prop⟩)
  let D (p : E) := d (ρ p)
  rw [show d = fun p : s => D p from funext fun p => (congrArg d (hρ p)).symm]
  obtain ⟨g, f, go, fo, w⟩ := isotopyData_cell hs (d := D) (hρ.backgroundPlot.mp hd) o.prop
  obtain ⟨u, uo, h⟩ := lift_isotopy hs w o.prop rfl go fo
  have a : ∀ p ∈ s, SingleGaugedIsotopy (D o) (D p) (g p) (f p) (u p) :=
    cover_all hs (h.mono fun _ h _ => h.one)
  let b (p : s) := a p p.prop
  refine ⟨fun p => (b p).insertion, fun p => (b p).backInsertion,
    ?_, ?_, Insertion.eq_unit (funext go) uo, Insertion.eq_unit ?_ ?_,
    fun p => ⟨(b p).left, (b p).right⟩⟩
  · exact h.mono fun t w r hr =>
      (w.reparam hr.change).insertionFamilyOn (fun y => b (t.i (r y)))
  · exact h.mono fun t w r hr =>
      (w.symm.reparam hr.change).insertionFamilyOn (fun y => (b (t.i (r y))).symm)
  · exact funext fun x => fixed_inv _ (go x)
  · funext x
    change (u o.val _)⁻¹ = 1
    simp [uo]

end

end OAI.Geometry.Skein.PhasedTangle
