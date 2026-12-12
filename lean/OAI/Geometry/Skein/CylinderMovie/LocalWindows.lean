import OAI.Geometry.Skein.CylinderMovie.GeneralPosition
import OAI.Geometry.Skein.CylinderMovie.LocalSupport
import OAI.Geometry.Skein.FramedFamily.FrameIsotopy

/-!
Freezing a section near singular events produces a transverse comparison section and a window valid
over nearby times.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

/-- A section compatible with pullback. -/
private structure AdmitsCut (a : Picture K M)
    (f : M.inside.X → (CylinderMovie.cylinder M).X) (r : M.inside.X) : Prop where
  avoid : f r ∉ a.centers
  trans : f r ∈ TangleCategory.support a.w → Surjective (pullFrame (Inner M) f a.w r)

private lemma cut_of_horizontal {a : Picture K M} {t r}
    {f : M.inside.X → (CylinderMovie.cylinder M).X}
    (e : f =ᶠ[𝓝 r] sliceInclusion t)
    (hg : CylinderMovie.RegularAt a (r, t)) : AdmitsCut a f r := by
  constructor
  · rw [e.eq_of_nhds]; exact hg.avoid
  · rw [pullFrame_germ a.w e, e.eq_of_nhds]; exact hg.lit

variable {x y : P.X → DecoratedTangle b} {a : ∀ p, Movie K (x p) (y p)} {p : P.X}

private lemma cut_near (ha : PictureFamily P s a) {r} (hp : p ∈ s)
    {f : P.X × M.inside.X → (CylinderMovie.cylinder M).X}
    (hf : SmoothAt (P.prod (Inner M)) (Ambient M) f (p, r))
    (c : AdmitsCut (a p).val (fun q => f (p, q)) r) :
    ∀ᶠ w in fiberNhds s (p, r),
      AdmitsCut (a w.1).val (fun q => f (w.1, q)) w.2 := by
  obtain ⟨g, hg⟩ := (ha.regularFamily.phaseCompatible p hp (f (p, r)) c.avoid).regularFrame
  have j := hg.pull hp hf c.trans
  have t := hf.smoothGermWithin.over_tends hp

  filter_upwards [self_mem_nhdsWithin,
    j.near.filter_mono nhdsWithin_le_nhds,
    t.eventually (ha.regularFamily.miss hp c.avoid),
    t.eventually (hg.near.filter_mono nhdsWithin_le_nhds)]
    with w hw j d k
  exact ⟨d, fun e => (j.jet hw ((j.test hw).mp ((k.test hw).mpr e))).1⟩

/-- Compatible sections give a family of acts. -/
private lemma cut_family (ha : PictureFamily P s a)
    (f : P.X × M.inside.X → (CylinderMovie.cylinder M).X)
    (hf : ∀ z, SmoothAt (P.prod (Inner M)) (Ambient M) f z)
    (vert : ∀ z, (f z).1 = z.2)
    (cut : ∀ p ∈ s, ∀ r, AdmitsCut (a p).val (fun q => f (p, q)) r) :
    ∃ x : P.X → DecoratedTangle b, DecoratedTangleFamilyOn P s x ∧
      ∀ p ∈ s, (x p).field = gaugePull (Inner M) (fun r => f (p, r)) 1 (a p).val.field := by
  classical
  let g p := gaugePull (Inner M) (fun r => f (p, r)) 1 (a p).val.field
  have kg : CompatibleFamily h P (Inner M) s (fun _ => b.phases) g := by
    intro z hz
    have c := cut _ hz z.2
    exact (ha.regularFamily.phaseCompatible z.1 hz (f z) c.avoid).pull
      (z := z) (F := f) (G := 1) (L := fun _ => b.phases)
      (area hz) (hf z).smoothGermWithin self_mem_nhdsWithin
      (by
        change GaugeAt _ _ (fun z => b.phases (f z).1) 1 _ _
        simp only [vert]
        exact .refl) c.trans

  have off : ∀ᶠ r in cocompact M.inside.X, ∀ p ∈ s, g p r = (x p).field r := by
    filter_upwards [ha.off] with r h p hp
    have e : (a p).val.field (f (p, r)) = still (x p) (f (p, r)) := by
      rw [show f (p, r) = (r, (f (p, r)).2) from Prod.ext (vert _) rfl]
      exact h p hp _
    unfold g
    rw [gaugePull_mono e, still, gaugePull_comp_one (hf (p, r)).slice smoothAt_fst,
      show Prod.fst ∘ (fun r => f (p, r)) = id from funext fun r => vert (p, r), gaugePull_id]

  let k (p : P.X) : DecoratedTangle b :=
    if hp : p ∈ s then
      realizeNear (a := g p) (fun r => (kg (p, r) hp).fiberwise hp
        (.of_forall fun _ => hp)) (x p) (off.mono fun _ h => h p hp)
    else x p
  have ek p (hp : p ∈ s) : (k p).field = g p := by simp only [k,dite_eq_left hp]; rfl
  exact ⟨k, ha.start.of_near
      (off.mono fun _ h p hp => by rw [ek p hp]; exact h p hp)
      (fun z hz => (kg z hz).congr (area hz) .rfl
        (mem_of_superset self_mem_nhdsWithin (fun w hw => congrFun (ek _ hw).symm w.2))),
    ek⟩

private theorem compact_shrink [T2Space P.X] (hs : IsCompact s) {u}
    (h : u ∈ 𝓝[s] p) :
    ∃ s', s' ∈ 𝓝[s] p ∧ IsCompact s' ∧ s' ⊆ s ∧ s' ⊆ u := by
  let := locallyCompact P
  obtain ⟨o, m, e⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨v, ⟨hv, cv⟩, i⟩ := (compact_basis_nhds p).mem_iff.mp m
  exact ⟨v ∩ s, (by rw [inter_comm]; exact inter_mem_nhdsWithin _ hv), cv.inter_right hs.isClosed,
    inter_subset_right, (inter_subset_inter_left s i).trans e⟩

private theorem mock [T2Space P.X] (ha : PictureFamily P s a)
    (hs : IsCompact s) (hp : p ∈ s)
    (t : P.X → OpenUnit) (ht : ∀ z, SmoothAt P openUnitInterval t z)
    {C} (hc : IsCompact C)
    (inside : singularPoints (a p).val (t p) ⊆ interior C)
    (finite : (singularPoints (a p).val (t p)).Finite) :
    ∃ s', s' ∈ 𝓝[s] p ∧ s' ⊆ s ∧ IsCompact s' ∧
      ∃ u : P.X → DecoratedTangle b, DecoratedTangleFamilyOn P s' u ∧ ∀ q ∈ s',
        singularPoints (a q).val (t q) ⊆ C ∧
        EqOn (CylinderMovie.slice (t q) (a q).val.field) (u q).field Cᶜ := by
  let := M.inside.hausdorff
  let := M.inside.secondCountable
  obtain ⟨g, sg, bg, z, o⟩ := bump (Inner M)
    isOpen_interior.isClosed_compl finite.isClosed
    (disjoint_left.mpr fun _ h m => h (inside m))

  let Q := openUnitInterval.prod P
  let v : Set Q.X := Prod.snd ⁻¹' s
  let f (w : Q.X × M.inside.X) : (CylinderMovie.cylinder M).X :=
    (w.2, lerpTime (g w.2) (t w.1.2) w.1.1)
  have sf w : SmoothAt (Q.prod (Inner M)) (Ambient M) f w :=
    smoothAt_snd.pair ((fuse_smooth (P := Q.prod (Inner M)) (mem_univ w)
      (p := g ∘ Prod.snd) (t := fun w => t w.1.2)
      (SmoothAt.comp (sg _) smoothAt_snd).smoothGermWithin (bg _)
      (SmoothAt.comp (ht _) smoothAt_fst.snd).smoothGermWithin smoothAt_fst.fst.smoothGermWithin).smoothAt univ_mem)

  let A (z : Q.X) := (a z.2).val
  let F (z : Q.X) q := f (z, q)
  have ef (w : Q.X) {q} (hq : q ∉ C) : F w =ᶠ[𝓝 q] sliceInclusion (t w.2) :=
    (z.filter_mono (nhds_le_nhdsSet (show q ∈ (interior C)ᶜ from
      fun h => hq (interior_subset h)))).mono fun r hr =>
      Prod.ext rfl ((congrArg (fun b => lerpTime b (t w.2) w.1) hr).trans (fuse_zero ..))

  have core : ∀ᶠ w in 𝓝[v] (t p, p), ∀ q ∈ C,
      CylinderMovie.Regular (A w) w.1 → AdmitsCut (A w) (F w) q := by
    apply compact_uniform hc
    intro q _
    by_cases d : CylinderMovie.RegularAt (a p).val (q, t p)
    · have hc : AdmitsCut (A (t p, p)) (F (t p, p)) q :=
        cut_of_horizontal (.of_forall fun r =>
          Prod.ext rfl (show lerpTime (g r) (t p) (t p) = _ by
            simpa using fuse_between (bg r) (t p) (t p))) d
      have h := cut_near (ha.reparam (r := Prod.snd) (Q := Q) (t := v)
        ⟨fun _ => id, fun _ _ => smoothAt_snd.smoothGermWithin⟩)
        (show (t p, p) ∈ v from hp) (sf _) hc
      exact h.mono fun _ c _ => c
    · have i := o.filter_mono (nhds_le_nhdsSet d)
      have h : Tendsto Prod.snd (fiberNhds v ((t p, p), q)) (𝓝 q) :=
        continuous_snd.continuousWithinAt
      filter_upwards [h.eventually (eventually_eventually_nhds.mpr i)]
        with w hw good
      refine cut_of_horizontal ?_ (good _)
      exact hw.mono fun r hr => Prod.ext rfl
        ((congrArg (fun b => lerpTime b (t w.1.2) w.1.1) hr).trans (fuse_one ..))
  obtain ⟨U, mU, D, mD, h⟩ := mem_nhds_prod_iff.mp
    (eventually_nhdsWithin_iff.mp core)
  obtain ⟨τ, hτ, mτ⟩ := (dense_regular (a p)).inter_nhds_nonempty mU

  have works : ∀ᶠ q in 𝓝[s] p, singularPoints (a q).val (t q) ⊆ C ∧
      ∀ r, AdmitsCut (a q).val (F (τ, q)) r := by
    have i := (continuousAt_id.prodMk continuousAt_const).eventually (ha.regular_near hs hτ)
    have j := (continuousAt_id.prodMk (ht p).continuous).eventually
      (ha.watch hs isOpen_interior (fun _ d => inside d))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds mD,
      nhdsWithin_le_nhds i, nhdsWithin_le_nhds j]
      with q qs qD hg hi
    have k : singularPoints (a q).val (t q) ⊆ C :=
      fun r hr => interior_subset (hi qs r hr)
    refine ⟨k, fun r => ?_⟩
    by_cases e : r ∈ C
    · exact h (a := (τ, q)) ⟨mτ, qD⟩ qs r e (hg qs)
    · exact cut_of_horizontal (ef _ e)
        (by_contradiction fun d => e (k d))
  obtain ⟨s', ms, c', i, j⟩ := compact_shrink hs works
  obtain ⟨u, hu, e⟩ := cut_family (ha.mono i) (fun z => F (τ, z.1) z.2)
    (fun z => SmoothAt.comp (sf _) (((smoothAt_const _).pair smoothAt_fst).pair smoothAt_snd))
    (fun _ => rfl) (fun q hq => (j hq).2)
  refine ⟨s', ms, i, c', u, hu, fun q hq => ⟨(j hq).1, ?_⟩⟩
  rw [e q hq]
  exact fun _ hr => gaugePull_germ _ (ef (τ, q) hr).symm rfl

variable [T2Space P.X] [SecondCountableTopology P.X]

/-- Lift act motion locally to a smooth family of operators. -/
lemma exists_local_action (hs : IsClosed s) (hx : DecoratedTangleFamilyOn P s x) (hp : p ∈ s) :
    ∃ s', s' ∈ 𝓝[s] p ∧ s' ⊆ s ∧ ∃ f : P.X → Unary b b, InsertionFamilyOn P s' f ∧
      f p = selfOp b ∧ (∀ q ∈ s', applyUnary (f q) (x p) = x q) ∧
      ∀ q ∈ s', Surjective (frameMap (f q)) := by
  let := M.inside.hausdorff
  let := M.inside.secondCountable
  let w q := (x q).field.frame
  have hc : DecoratedTangleFamilyOn P s (fun _ => x p) := .const _
  obtain ⟨B, cB, off⟩ := mem_cocompact.mp (hc.agree hx)
  have pr : NormalDisplacement.FramePairAt P (Inner M) B univ (fun _ => w p) w s p :=
    ⟨hp, rfl, (fun _ _ => (hc.compatible _ hp).regularFrame), (fun _ _ => (hx.compatible _ hp).regularFrame),
      mem_of_superset self_mem_nhdsWithin
        (fun q hq _ hr => congrArg Fiber.frame (off hr q hq))⟩
  obtain ⟨L, cL, _, g, fixed, base, moves⟩ := ambient_motion
    (D := {p}) isClosed_singleton (fun _ : Unit => hs) cB isOpen_univ (subset_univ _)
    (a := fun _ => w p) (b := w)
    (fun _ q hq => (show q = p from hq.1).symm ▸ pr)
    (α := fun _ => 1) (fun _ _ _ => (smoothAt_const _).smoothGermWithin)

  have idp := base p (.inl rfl)
  have hg := moves () p ⟨rfl, hp⟩
  have pos := crown_positive M.inside.orientation hp (hg.self_of_nhdsWithin hp).1
    idp cL (.of_forall fixed)
  let v := {q | q ∈ s ∧ SmoothDiffeoFamily P (Inner M) (Inner M) s g q ∧
    ∃ F : Unary b b, frameMap F = g q ∧ applyUnary F (x p) = x q}
  have mv : v ∈ 𝓝[s] p := by
    filter_upwards [self_mem_nhdsWithin, hg, pos] with q hq h hp'
    let e : Manifold.Collars.OrientedEmbedding M.inside M.inside := ⟨g q, hp'.1, hp'.2.1⟩
    obtain ⟨F, ⟨ef, af⟩, _⟩ := insertionSample_insertion (b := fun _ : Unit => b) (fun _ => e)
      (fun _ _ h => (h rfl).elim)
      (fun _ => x p) (x q) (fun _ => h.2 rfl)
    exact ⟨hq, h.1, F, congrArg Manifold.Collars.OrientedEmbedding.f (congrFun ef ()), af⟩

  let : Nonempty (Unary b b) := ⟨selfOp _⟩
  choose! f ef af using fun q (hq : q ∈ v) => hq.2.2
  have i : v ⊆ s := fun _ h => h.1
  have pv : p ∈ v := mem_of_mem_nhdsWithin hp mv

  have hf : InsertionSmooth P v f := fun _ z hz =>
    ((hz.2.1 z.2).mono
      (mem_of_superset self_mem_nhdsWithin (fun _ h => i h))).congr
      (mem_of_superset self_mem_nhdsWithin (fun w hw => congrFun (ef _ hw).symm w.2))
  have hx' : DecoratedTangleFamilyOn P v x :=
    hx.reparam (r := id) ⟨i, fun _ _ => smoothAt_id.smoothGermWithin⟩
  refine ⟨v, mv, i, f, hf.familyOn (fun _ _ => x p) (fun _ => .const _)
    (hx'.congr (fun _ _ => rfl) (fun q hq => congrArg DecoratedTangle.field (af q hq).symm)),
    ?_, af, fun q hq => (ef q hq).symm ▸ (g q).bijective.2⟩
  exact Insertion.insertionSample_ext
    (funext fun _ => Manifold.Collars.OrientedEmbedding.ext_fun ((ef p pv).trans (funext idp)))
    (fun _ => x p) (af p pv)

variable {S : ∀ {M : Manifold.Collars.CollaredPiece 2}, Background h M → Prop}

def LocallyCovered (S : ∀ {M : Manifold.Collars.CollaredPiece 2}, Background h M → Prop) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} (b : Background h M) (E : Set M.inside.X),
    E.encard ≤ 2 → ∀ U, IsOpen U → E ⊆ U →
    ∃ C : Set M.inside.X, IsCompact C ∧ E ⊆ interior C ∧
      ∀ u : DecoratedTangle b, ∃ (N : Manifold.Collars.CollaredPiece 2) (c : Background h N), S c ∧
        ∃ (F : Unary c b) (y : DecoratedTangle c),
          applyUnary F y = u ∧ C ⊆ frameRange F ∧
          ∃ D, IsCompact D ∧ D ⊆ U ∧ frameRange F ⊆ D

theorem PictureFamily.localWindow_near (ha : PictureFamily P s a) (shelter : LocallyCovered S)
    (hs : IsCompact s) (hp : p ∈ s)
    (t : P.X → OpenUnit) (ht : ∀ z, SmoothAt P openUnitInterval t z)
    (two : (singularPoints (a p).val (t p)).encard ≤ 2)
    (W : P.X × M.inside.X → Prop)
    (hw : ∀ q ∈ singularPoints (a p).val (t p), ∀ᶠ z in fiberNhds s (p, q), W z) :
    ∃ s', s' ∈ 𝓝[s] p ∧ ∃ (N : Manifold.Collars.CollaredPiece 2) (c : Background h N), S c ∧
      ∃ f : P.X → Unary c b, LocalWindow P s' (fun q => (a q).val) t f ∧
        ∀ z ∈ s', ∀ r ∈ frameRange (f z), W (z, r) := by
  let V := interior {z | z.1 ∈ s → W z}
  have i q (m : q ∈ singularPoints (a p).val (t p)) : (p, q) ∈ V :=
    mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp (hw q m))

  obtain ⟨C, hC, e, capture⟩ := shelter b _ two (Prod.mk p ⁻¹' V)
    (isOpen_interior.preimage (continuous_const.prodMk continuous_id)) (fun _ m => i _ m)
  obtain ⟨v, mv, vs, cv, u, hu, h⟩ := mock ha hs hp t ht hC e
    (encard_lt_top_iff.mp (two.trans_lt (by decide)))
  have pv : p ∈ v := mem_of_mem_nhdsWithin hp mv
  obtain ⟨N, c, cs, F, y, fy, cf, D, hD, dv, fd⟩ := capture (u p)
  obtain ⟨v', mv', i, g, hg, gp, apg, _⟩ := exists_local_action cv.isClosed hu pv
  let f z := nest (g z) F
  have hf : InsertionFamilyOn P v' f := nest_wide hg (.const _)
  have pv' : p ∈ v' := mem_of_mem_nhdsWithin pv mv'
  have rg : ∀ᶠ z in 𝓝[v'] p, ∀ r ∈ C, r ∈ frameRange (f z) :=
    compact_uniform hC fun r m =>
      frameRange_near hf (z := (p, r)) pv' (by
        change r ∈ range (frameMap (nest (g p) F))
        rw [frame_nest, gp, frame_self]
        exact cf m)

  have wd : ∀ᶠ z in 𝓝[v'] p, ∀ r ∈ D, (z, frameMap (g z) r) ∈ V :=
    compact_uniform hD fun r m =>
      (continuousWithinAt_fst.prodMk
        ((hg.smooth () (p,r) pv').continuous pv')) (isOpen_interior.mem_nhds (by
          change (p, frameMap (g p) r) ∈ V
          rw [gp, frame_self]
          exact dv m))

  have vv : 𝓝[s] p ≤ 𝓝[v'] p :=
    (nhdsWithin_le_of_mem mv).trans (nhdsWithin_le_of_mem mv')
  obtain ⟨s', ms', cs', is, h'⟩ := compact_shrink hs
    (vv ((rg.and wd).and self_mem_nhdsWithin))
  have i' : s' ⊆ v' := fun _ h => (h' h).2
  obtain ⟨B, hB, j⟩ := familyEmbedding_contains hf (cs'.prod hC)
    (fun _ h => ⟨i' h.1, (h' h.1).1.1 _ h.2⟩)
  refine ⟨s', ms', N, c, cs, f, ⟨hf.reparam (r := id) ⟨i', fun _ _ => smoothAt_id.smoothGermWithin⟩,
    y, B, hB, fun z mz => ⟨?_, ?_⟩⟩, ?_⟩
  · intro r d
    exact j (z, r) ⟨mz, (h z (i (i' mz))).1 (fun e => e.avoid d)⟩
  · unfold f
    rw [nest_applyUnary, fy, apg z (i' mz)]
    exact fun r e => (h z (i (i' mz))).2 (fun m => e (j (z, r) ⟨mz, m⟩))

  · rintro z mz _ ⟨r, rfl⟩
    have vr : (z, frameMap (f z) r) ∈ V := by
      unfold f; rw [frame_nest]
      exact (h' mz).1.2 _ (fd ⟨r, rfl⟩)
    exact interior_subset vr (is mz)

/-- Around a time and a parameter. -/
theorem PictureFamily.windowFamilyOn_near (ha : PictureFamily P s a) (shelter : LocallyCovered S)
    (hs : IsCompact s) (hp : p ∈ s)
    {t : OpenUnit} (two : (singularPoints (a p).val t).encard ≤ 2) :
    ∃ v ∈ 𝓝[s] p, ∃ I ∈ 𝓝 t, ∃ (N : Manifold.Collars.CollaredPiece 2) (c : Background h N),
      S c ∧ ∃ f : P.X → OpenUnit → Unary c b,
        WindowFamilyOn P (v ×ˢ I) (fun q => (a q).val) f := by
  let : T2Space (P.prod openUnitInterval).X := inferInstanceAs (T2Space (P.X × OpenUnit))
  let : SecondCountableTopology (P.prod openUnitInterval).X :=
    inferInstanceAs (SecondCountableTopology (P.X × OpenUnit))
  let := locallyCompact openUnitInterval
  obtain ⟨U, hU, m⟩ := exists_compact_mem_nhds t
  obtain ⟨v, mv, N, c, hc, f, j, _⟩ :=
    (ha.reparam (Q := P.prod openUnitInterval) (t := s ×ˢ U) (r := Prod.fst)
      ⟨fun _ h => h.1, fun _ _ => smoothAt_fst.smoothGermWithin⟩).localWindow_near shelter
        (hs.prod hU) (p := (p, t)) ⟨hp, mem_of_mem_nhds m⟩
        Prod.snd (fun _ => smoothAt_snd) two
        (fun _ => True) (fun _ _ => .of_forall (fun _ => trivial))
  rw [nhdsWithin_prod_eq, nhdsWithin_eq_nhds.mpr m] at mv

  obtain ⟨D, d, I, hI, e⟩ := mem_prod_iff.mp mv
  exact ⟨D, d, I, hI, N, c, hc, curry f, j.mono e⟩

section Single
variable {x y : DecoratedTangle b} {a : Movie K x y} {t : OpenUnit}

theorem view_near_in (shelter : LocallyCovered S)
    (two : (singularPoints a.val t).encard ≤ 2)
    (W : OpenUnit × M.inside.X → Prop)
    (hw : ∀ q ∈ singularPoints a.val t, ∀ᶠ z in 𝓝 (t, q), W z) :
    ∃ I ∈ 𝓝 t, ∃ (N : Manifold.Collars.CollaredPiece 2) (c : Background h N), S c ∧
      ∃ f : OpenUnit → Unary c b, View a.val I f ∧
        ∀ z ∈ I, ∀ r ∈ frameRange (f z), W (z, r) := by
  let := locallyCompact openUnitInterval
  obtain ⟨U, hU, m⟩ := exists_compact_mem_nhds t
  rw [← nhdsWithin_eq_nhds.mpr m]
  exact (PictureFamily.const (P := openUnitInterval) a).localWindow_near shelter
    hU (mem_of_mem_nhds m) id (fun _ => smoothAt_id) two W
    (fun _ h => nhdsWithin_le_nhds (hw _ h))

theorem view_near (shelter : LocallyCovered S)
    (two : (singularPoints a.val t).encard ≤ 2) :
    ∃ I ∈ 𝓝 t, ∃ (N : Manifold.Collars.CollaredPiece 2) (c : Background h N),
      S c ∧ ∃ f : OpenUnit → Unary c b, View a.val I f := by
  obtain ⟨I, m, N, c, h, f, j, _⟩ := view_near_in shelter two (fun _ => True)
    (fun _ _ => .of_forall fun _ => trivial)
  exact ⟨I, m, N, c, h, f, j⟩

theorem View.holds_near {I} {f : OpenUnit → Unary c b}
    (v : View a.val I f) (ht : t ∈ I)
    (q) (hq : q ∈ singularPoints a.val t) :
    ∀ᶠ z in 𝓝 (t, q), z.1 ∈ I → z.2 ∈ frameRange (f z.1) := by
  obtain ⟨B, _, j⟩ := LocalWindow.catching v
  exact eventually_nhdsWithin_iff.mp
    (frameRange_near v.wide ht (image_subset_range _ _ (j t ht q hq)))

theorem view_refine {N' : Manifold.Collars.CollaredPiece 2} {c' : Background h N'}
    {I J} {f : OpenUnit → Unary c b} {g : OpenUnit → Unary c' b}
    (shelter : LocallyCovered S) (two : (singularPoints a.val t).encard ≤ 2)
    (v : View a.val I f) (w : View a.val J g) (hi : t ∈ I) (hj : t ∈ J) :
    ∃ L ∈ 𝓝 t, ∃ (T : Manifold.Collars.CollaredPiece 2) (d : Background h T), S d ∧
      ∃ k : OpenUnit → Unary d b, View a.val L k ∧
        (∀ z ∈ L, z ∈ I → frameRange (k z) ⊆ frameRange (f z)) ∧
        ∀ z ∈ L, z ∈ J → frameRange (k z) ⊆ frameRange (g z) := by
  obtain ⟨L, m, T, d, h, k, e, r⟩ := view_near_in shelter two _
    (fun q hq => (v.holds_near hi q hq).and (w.holds_near hj q hq))
  exact ⟨L, m, T, d, h, k, e,
    fun z h i q m => (r z h q m).1 i, fun z h i q m => (r z h q m).2 i⟩

end Single

inductive DomainPairs (S : ∀ {M : Manifold.Collars.CollaredPiece 2}, Background h M → Prop)
    {M : Manifold.Collars.CollaredPiece 2} (b : Background h M) :
    Prop where
  | basic (h : S b)
  | pair {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
      (he : ∀ i, S (e i)) (w : ∀ i, DecoratedTangle (e i)) (J : Insertion e b) (hj : J.CoversTarget)
  | empty (h : IsEmpty M.inside.X)

def Centers (S : ∀ {M : Manifold.Collars.CollaredPiece 2}, Background h M → Prop) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} (b : Background h M) (q : M.inside.X) (U), IsOpen U → q ∈
    U →
    ∃ C D : Set M.inside.X,
      IsCompact C ∧ q ∈ interior C ∧ IsCompact D ∧ D ⊆ U ∧
      ∀ u : DecoratedTangle b, ∃ (N : Manifold.Collars.CollaredPiece 2) (c : Background h N),
        S c ∧ ∃ (F : Unary c b) (x : DecoratedTangle c),
          applyUnary F x = u ∧ C ⊆ frameRange F ∧ frameRange F ⊆ D

theorem gatherSlots {ι : Type} [Finite ι]
    {B : ι → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
    {J : Insertion e c} (j : J.CoversTarget)
    (f : ∀ i, Unary (e i) b)
    (d : Pairwise (fun i k => Disjoint (frameRange (f i)) (frameRange (f k))))
    (w : ∀ i, DecoratedTangle (e i)) {u : DecoratedTangle b} (a : ∀ i, applyUnary (f i) (w i) = u) :
    ∃ F : Unary c b,
      applyUnary F (J.insert w) = u ∧ frameRange F = ⋃ i, frameRange (f i) := by
  obtain ⟨G, ⟨eg, ag⟩, _⟩ := insertionSample_insertion (fun i => (f i).placements ()) d w u
    (fun i => by rw [← a i]; exact (f i).back_decoratedTangle (fun _ => w i) ())
  obtain ⟨F, rfl⟩ := j.gathers w G
  have e i : frameMap (f i) = frameMap F ∘ (J.placements i).f := by
    unfold frameMap; rw [← show _ = (f i).placements () from congrFun eg i, Insertion.placements_bind]; rfl
  refine ⟨F, ag, ?_⟩
  unfold frameRange
  simp_rw [e]
  refine subset_antisymm ?_ (iUnion_subset (fun _ => range_comp_subset_range ..))
  rintro _ ⟨z, rfl⟩
  obtain ⟨i, r, rfl⟩ := j.slot z
  exact mem_iUnion.mpr ⟨i, r, rfl⟩

theorem Centers.locallyCovered (hc : Centers S) : LocallyCovered (DomainPairs S) := by
  intro M b E h U o i
  rcases h.lt_or_eq with h|h
  · rcases E.eq_empty_or_nonempty with rfl|⟨q,m⟩
    · refine ⟨∅, isCompact_empty, empty_subset _, fun u => ?_⟩
      obtain ⟨N, c, J, j⟩ := exists_covering_insertion (b := fun _ : Empty => b) (fun i => i.elim)
      obtain ⟨F, m, r⟩ := gatherSlots j (fun i => i.elim)
        (fun i => i.elim) (fun i => i.elim) (u := u) (fun i => i.elim)
      exact ⟨N, c, .empty ⟨fun x => (j.slot x).choose.elim⟩, F, _, m,
        empty_subset _,∅,isCompact_empty,empty_subset _,by simp [r]⟩
    · have e : E.encard ≤ 1 := by
        by_contra! d
        exact h.not_ge (show 1+1 ≤ E.encard from Order.add_one_le_of_lt d)
      obtain ⟨C, D, c, g, d, j, k⟩ := hc b q U o (i m)
      refine ⟨C, c, fun r n => encard_le_one_iff.mp e q r m n ▸ g, fun u => ?_⟩
      obtain ⟨N, a, s, F, x, v, f, h⟩ := k u
      exact ⟨N, a, .basic s, F, x, v, f, D, d, j, h⟩
  obtain ⟨l, r, n, rfl⟩ := encard_eq_two.mp h
  let := M.inside.hausdorff
  obtain ⟨A, R, oA, oR, mA, mR, d⟩ := t2_separation n
  let Z : Bool → _ := fun i => if i then r else l
  let Y : Bool → _ := fun i => if i then R else A
  have z k : Z k ∈ Y k ∩ U := by
    cases k
    · exact ⟨mA, i (by simp [Z])⟩
    · exact ⟨mR, i (by simp [Z])⟩
  choose C D c i dD j k using fun w => hc b (Z w) (Y w ∩ U)
    (IsOpen.inter (by cases w; exact oA; exact oR) o) (z w)
  refine ⟨⋃ w, C w, isCompact_iUnion c, ?_, fun u => ?_⟩
  · exact insert_subset (interior_mono (subset_iUnion C false) (i false))
      (singleton_subset_iff.mpr (interior_mono (subset_iUnion C true) (i true)))

  choose B e s f x v i j' using fun w => k w u
  obtain ⟨N, a, J, t⟩ := exists_covering_insertion x
  obtain ⟨F, v, r⟩ := gatherSlots t f
    (by
      have m w : frameRange (f w) ⊆ Y w :=
        (j' w).trans ((j w).trans inter_subset_left)
      intro l r h
      cases l <;> cases r
      · contradiction
      · exact d.mono (m _) (m _)
      · exact d.symm.mono (m _) (m _)
      · contradiction) x v

  exact ⟨N, a, .pair s x J t, F, _, v, r.symm ▸ iUnion_mono i,
    ⋃ w, D w, isCompact_iUnion dD,
    iUnion_subset fun w => (j w).trans inter_subset_right, r.symm ▸ iUnion_mono j'⟩

lemma factor_pair {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
    {J : Insertion e c} (j : J.CoversTarget) (w : ∀ i, DecoratedTangle (e i))
    [PreconnectedSpace M.inside.X]
    (F : Unary b c) (u : DecoratedTangle b) :
    (∃ z H, F = nest (slotL J z) H) ∨
      ∃ z H, F = nest (slotR J z) H := by
  obtain ⟨i, h⟩ : ∃ i, frameRange F ⊆ range (J.placements i).f := by
    cases isEmpty_or_nonempty M.inside.X with
    | inl m => exact ⟨false,by rintro _ ⟨x,_⟩; exact (m.false x).elim⟩
    | inr m =>
      obtain ⟨x⟩ := m
      obtain ⟨i, h⟩ := j.slot (frameMap F x)
      have g : IsClopen (range (J.placements i).f) :=
        ⟨(j.closed i).isClosed_range, (J.placements i).embedding.isOpen_range⟩
      have q : frameMap F ⁻¹' range (J.placements i).f = univ :=
        (g.preimage (F.placements ()).embedding.continuous).eq_univ ⟨x, h⟩
      exact ⟨i, range_subset_iff.mpr fun y => q.ge (mem_univ y)⟩
  obtain ⟨z, hz⟩ := j.surjective w (applyUnary F u)
  have a : applyBinary J (z false) (z true) = applyUnary F u :=
    (congrArg J.insert (funext (fun i => by cases i <;> rfl))).trans hz

  cases i
  · obtain ⟨H, k⟩ := (slotL J (z true)).bind_factor F (fun _ => u)
      ⟨fun _ => z false, a⟩ (fun _ => h)
    exact .inl ⟨_, H, k.symm⟩
  · obtain ⟨H, k⟩ := (slotR J (z false)).bind_factor F (fun _ => u)
      ⟨fun _ => z true, a⟩ (fun _ => h)
    exact .inr ⟨_, H, k.symm⟩

lemma act_void (h : IsEmpty M.inside.X) (x y : DecoratedTangle b) : x = y :=
  DecoratedTangle.ext (funext (fun r => (h.false r).elim))

lemma picture_void (h : IsEmpty M.inside.X) (a d : Picture K M) : a = d := by
  have r (l : List (LabeledGerm K (CylinderMovie.cylinder M))) : l = [] := by
    cases l with
    | nil => rfl
    | cons p _ => exact (h.false p.center.1).elim
  exact GermDiagram.ext (funext (fun w => (h.false w.1).elim)) ((r _).trans (r _).symm)

end

end OAI.Geometry.Skein.CylinderMovie
