import OAI.Geometry.Skein.PhasedTangle.UnaryAndBinary

/-!
Phase decorations prescribed near the boundary extend to regular backgrounds.
-/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter _root_.Topology TopologicalSpace OAI.Topology.HermitianLine

variable {X : Type} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X]

variable {L : Line X} {s : Set X} {f : X → Circle}

private theorem extend_piece (hL : L.LocallyTrivial) (hs : IsClosed s) {t : Set X} (ht : IsOpen t)
    (hf : L.SectionOn f (s ∩ t)) :
    ∃ u g, IsOpen u ∧ u ⊆ t ∧ s ∩ t ⊆ u ∧ L.SectionOn g u ∧ EqOn g f s := by
  classical
  let i : t → X := Subtype.val
  have he : IsOpenEmbedding i := ht.isOpenEmbedding_subtypeVal
  obtain ⟨v, h, ov, hv, good, same⟩ := (hL.pull he.continuous).extend_nhds
    (hs.preimage he.continuous)
    (hf.pull he.continuous.continuousOn (fun x hx => ⟨hx, x.prop⟩))
  let g (x : X) := if hx : x ∈ t then h ⟨x, hx⟩ else f x
  have gi : g ∘ i = h := funext fun x => dite_eq_left x.property
  refine ⟨i '' v, g, he.isOpenMap _ ov, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.property
  · exact fun x hx => ⟨⟨x, hx.2⟩, hv hx.1, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hi : (L.pull i).SectionAt (g ∘ i) x := gi ▸ good.at_of_mem (ov.mem_nhds hx)
    refine Line.SectionAt.within ?_ _
    rw [Line.SectionAt, Line.within_iff, continuousWithinAt_univ, ContinuousAt,
      ← he.map_nhds_eq x, tendsto_map'_iff]
    exact hi.continuousAt (L.pull_within i _ _)
  · intro x hx
    dsimp only [g]
    split
    · exact same hx
    · rfl

variable {B : X → LocalPhases}

private theorem encode_chart (hL : L.LocallyTrivial) (hs : IsClosed s) (hB : Regular B s)
    (he : (line B).EqOn L s)
    (n : ℕ) {w : Set X} (ow : IsOpen w) (away : s ⊆ (closure w)ᶜ)
    (hw : L.SectionOn f w) :
    ∃ u g, IsOpen u ∧ w ⊆ u ∧
      (∀ x ∈ s, x ∈ u ↔ n ∈ (B x).charts) ∧ EqOn g (sectionOf B n) s ∧ L.SectionOn g u := by
  classical
  let bad := {x | x ∈ s ∧ n ∉ (B x).charts}
  let t := (closure bad)ᶜ ∩ (closure w)ᶜ
  have test x (hx : x ∈ s) : x ∈ t ↔ n ∈ (B x).charts := by
    constructor
    · intro ht; exact by_contradiction fun hn => ht.1 (subset_closure ⟨hx, hn⟩)
    intro hn
    have m : badᶜ ∈ 𝓝 x :=
      (eventually_nhdsWithin_iff.mp (hB x hx n hn).1).mono fun _ hy hb => hb.2 (hy hb.1)
    exact ⟨by rw [← interior_compl]; exact mem_interior_iff_mem_nhds.mpr m, away hx⟩
  obtain ⟨v, g, ov, vt, inc, hg, matchG⟩ := extend_piece hL hs
    (show IsOpen t from isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl)
    (f := sectionOf B n) (fun x hx =>
      ((hB x hx.1 n ((test x hx.1).mp hx.2)).2.matched he hx.1).mono inter_subset_left)
  refine ⟨w ∪ v, w.piecewise f g, ow.union ov, subset_union_left, ?_, ?_, ?_⟩
  · intro x hx
    rw [← test x hx]
    exact ⟨fun h => vt (h.resolve_left (mt (@subset_closure _ _ w x) (away hx))),
      fun h => .inr (inc ⟨hx, h⟩)⟩
  · intro x hx
    have nx : x ∉ w := fun h => away hx (subset_closure h)
    rw [piecewise_eq_of_notMem _ _ _ nx]
    exact matchG hx
  · apply Line.SectionOn.loc
    rintro x (hx|hx)
    · exact ⟨w, mem_nhdsWithin_of_mem_nhds (ow.mem_nhds hx),
        hw.congr (fun _ hy => piecewise_eq_of_mem _ _ _ hy)⟩
    · exact ⟨v, mem_nhdsWithin_of_mem_nhds (ov.mem_nhds hx),
        hg.congr (fun _ hy => piecewise_eq_of_notMem _ _ _ (fun h => (vt hy).2 (subset_closure h)))⟩

theorem encode_relative (hL : L.LocallyTrivial) (hs : IsClosed s) (hB : Regular B s)
    (he : (line B).EqOn L s) :
    ∃ C, Regular C univ ∧ line C = L ∧ EqOn C B s := by
  classical
  by_cases hall : s = univ
  · subst s
    exact ⟨B, hB, Line.eqOn_univ.mp he, fun _ _ => rfl⟩
  have aux (x : ↥(sᶜ)) :
      ∃ t f, IsOpen t ∧ x.1 ∈ t ∧ s ⊆ (closure t)ᶜ ∧ L.SectionOn f t := by
    obtain ⟨f, v, hv, good⟩ := hL x.1 trivial
    rw [nhdsWithin_univ] at hv
    obtain ⟨u, hu, cu, inc⟩ :=
      exists_mem_nhds_isClosed_subset (inter_mem hv (hs.isOpen_compl.mem_nhds x.2))
    exact ⟨interior u, f, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu,
      fun _ hy he => (inc (closure_minimal interior_subset cu he)).2 hy,
      good.mono (fun _ hy => (inc (interior_subset hy)).1)⟩
  choose t f ot ht away good using aux
  obtain ⟨T, hT, eT⟩ := TopologicalSpace.isOpen_iUnion_countable t ot
  have cov (x : ↥(sᶜ)) : ∃ y, ∃ (_ : y ∈ T), x.1 ∈ t y :=
    mem_iUnion₂.mp (eT.symm ▸ mem_iUnion.mpr ⟨x, ht x⟩)
  obtain ⟨q, rfl⟩ := hT.exists_eq_range (by
    obtain ⟨x, hx⟩ := nonempty_compl.mpr hall
    obtain ⟨y, hy, _⟩ := cov ⟨x, hx⟩
    exact ⟨y, hy⟩)
  choose u g ou inc test equal hg using fun n =>
    encode_chart hL hs hB he n (ot (q n)) (away (q n)) (good (q n))
  have ne x : {n | x ∈ u n}.Nonempty := by
    by_cases hx : x ∈ s
    · exact ⟨(B x).index, (test _ x hx).mpr (B x).index_mem⟩
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := cov ⟨x, hx⟩
    exact ⟨n, inc n h⟩
  let C (x) : LocalPhases := ⟨_, ne x, fun n => g n x⟩
  have hsec x n (hn : n ∈ (C x).charts) : L.SectionAt (sectionOf C n) x :=
    (hg n).at_of_mem ((ou n).mem_nhds hn)
  have eq : line C = L :=
    Line.eqOn_univ.mp fun x _ =>
      (line_index _ _ _).symm.trans (hsec x _ (C x).index_mem)
  refine ⟨C, fun x _ n hn =>
      ⟨mem_nhdsWithin_of_mem_nhds ((ou n).mem_nhds hn), eq.symm ▸ hsec x n hn⟩,
    eq, fun x hx => ?_⟩
  have hz (a b : LocalPhases) (hd : a.charts = b.charts) (hu : a.sections = b.sections) :
      a = b := by
    cases a; cases b; congr
  exact hz _ _ (ext fun n => test n x hx) (funext fun n => equal n hx)

theorem encode_tail [LocallyCompactSpace X] (hL : L.LocallyTrivial)
    (hB : ∀ᶠ x in cocompact X, RegularAt B univ x ∧ Line.view univ x (line B) =
        Line.view univ x L) :
    ∃ C, Regular C univ ∧ line C = L ∧ C =ᶠ[cocompact X] B := by
  obtain ⟨K, hk, hi⟩ := mem_cocompact.mp hB
  obtain ⟨K', hl, inc⟩ := exists_compact_superset hk
  let t := (interior K')ᶜ
  have rel : t ⊆ Kᶜ := compl_subset_compl.mpr inc
  have hr : Regular B t := fun _ hx => (hi (rel hx)).1.enlarge univ_mem
  have he : (line B).EqOn L t := by
    intro x hx
    have ha : L.SectionAt (sectionOf B (B x).index) x := (hi (rel hx)).2
    exact ha.within t
  obtain ⟨C, hc, e, same⟩ := encode_relative hL isOpen_interior.isClosed_compl hr he
  exact ⟨C, hc, e, mem_of_superset hl.compl_mem_cocompact
    (fun _ hx => same (fun h => hx (interior_subset h)))⟩

end

end OAI.Geometry.Skein.PhasedTangle

/-! Every tangle admits *some* twisted phase. -/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

variable {N : Manifold.Collars.CollaredPiece 2}

section
variable {G : Manifold.Collars.OrientedManifold n}

local instance locallyCompact_interior (G : Manifold.Collars.OrientedManifold n) : LocallyCompactSpace G.X :=
  letI : LocallyCompactSpace G.atlas.H :=
    G.atlas.toModel.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  ChartedSpace.locallyCompactSpace G.atlas.H G.X

theorem addBackground_tail {w : Frame G.toOpenManifold} {B : G.X → LocalPhases}
    (hw : ∀ x, RegularFrameAt G.toOpenManifold w x)
    (hB : ∀ᶠ x in cocompact G.X, RegularAt B univ x ∧
      CompatibleAt .lifted G.toOpenManifold B (makeField w 1) univ x) :
    ∃ L, Regular L univ ∧ CompatibleField .lifted G.toOpenManifold L (makeField w 1) ∧
      L =ᶠ[cocompact G.X] B := by
  have h : ∀ᶠ x in cocompact G.X, RegularAt B univ x ∧
      Line.view univ x (line B) = Line.view univ x (phaseLine G.toOpenManifold w)⁻¹ := by
    filter_upwards [hB] with x hx
    have e : germ univ x 1 = Line.view univ x (line B * phaseLine G.toOpenManifold w) :=
      hx.2.phased rfl
    rw [map_one, map_mul] at e
    exact ⟨hx.1, by rw [map_inv]; exact eq_inv_of_mul_eq_one_left e.symm⟩
  obtain ⟨L, hr, he, hc⟩ := encode_tail (phaseLine_bundle hw).inv h
  refine ⟨L, hr, fun x => ⟨hw x, by simp, fun _ => ?_⟩, hc⟩
  change (line L * phaseLine G.toOpenManifold w).SectionWithinAt 1 univ x
  rw [he, inv_mul_cancel]
  exact Line.within_one.mpr continuousWithinAt_const

end

theorem AddBackground.boundary {G : Manifold.Collars.OrientedManifold 2}
    (p : FramedPoints G.toOpenManifold) :
    ∃ L, Regular L univ ∧ CompatibleField .lifted G.toOpenManifold L (makeField p.w 1) ∧
      L =ᶠ[cocompact G.X] 1 := by
  apply addBackground_tail (regularFrameAt_spot p)
  filter_upwards [(spot_compact p).compl_mem_cocompact] with x hx
  exact ⟨regular_const _ _ _ trivial,
    ⟨regularFrameAt_spot p x,by simp,fun _ => by rw [line_one,one_mul]; exact phaseLine_off hx⟩⟩

theorem near_atInfinity {M : Manifold.Collars.CollaredPiece n} {p : M.inside.X → Prop}
    (hf : ∀ᶠ x in atInfinity M, p x) :
    ∀ᶠ x in atInfinity M, ∀ᶠ y in 𝓝 x, p y := by
  obtain ⟨_, hk, hi⟩ := (eventually_atInfinity _ _).mp hf
  exact (eventually_atInfinity _ _).mpr ⟨_, hk, fun _ hx =>
    (M.interiorInclusion_embedding.continuous.continuousAt.eventually
      (hk.isClosed.isOpen_compl.mem_nhds hx)).mono fun _ => hi _⟩

theorem near_nearBoundary {M : Manifold.Collars.CollaredPiece n} {p : M.bd.X × OpenUnit → Prop}
    (he : ∀ᶠ z in nearBoundary M, p z) :
    ∀ᶠ z in nearBoundary M, ∀ᶠ y in 𝓝 z, p y :=
  let ⟨d, hd⟩ := he
  ⟨d, fun z hz => (continuous_snd.continuousAt.eventually
    (isOpen_Iio.mem_nhds (show z.2 ∈ Iio d from hz))).mono fun _ => hd _⟩

theorem half_compact (d : Half) : IsCompact {x : Half | x ≤ d} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [show _ '' _ = Icc (0 : ℝ) d.val from ext fun _ => by
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.prop.1, hx⟩
    · intro h
      exact ⟨⟨_, h.1, h.2.trans_lt d.prop.2⟩, h.2, rfl⟩]
  exact isCompact_Icc

theorem nearBoundary_extend (M : Manifold.Collars.CollaredPiece n) {X : Type} {a : X}
    {p : M.bd.X → X}
    (hp : ∀ᶠ y in cocompact M.bd.X, p y = a) :
    ∃ f : M.inside.X → X, (∀ᶠ x in atInfinity M, f x = a) ∧
      ∀ᶠ z in nearBoundary M, f (M.body.innerCollar z) = p z.1 := by
  classical
  let d : OpenUnit := ⟨1/2, by norm_num⟩
  let f x := if h : ∃ z, M.body.innerCollar z = x ∧ z.2 < d then p h.choose.1 else a
  refine ⟨f, ?_, d, ?_⟩
  · obtain ⟨_, hk, hi⟩ := mem_cocompact.mp hp
    refine (eventually_atInfinity _ _).mpr ⟨_,
      (hk.prod (half_compact (toHalf d))).image M.body.collar.emb.continuous, ?_⟩
    intro x hx
    unfold f
    split
    · rename_i h
      exact hi (fun he => hx ⟨(h.choose.1, toHalf h.choose.2),
        ⟨he, h.choose_spec.2.le⟩,
        (M.interiorInclusion_innerCollar _ _).symm.trans (congrArg _ h.choose_spec.1)⟩)
    · rfl
  · intro z hz
    have h : ∃ y, M.body.innerCollar y = M.body.innerCollar z ∧ y.2 < d := ⟨z, rfl, hz⟩
    simp only [mem_ofPred_eq, f, dite_eq_left h, M.innerCollar_embedding.injective h.choose_spec.1]

theorem regular_here {A : OpenManifold m} {G : OpenManifold n} {f : A.X → G.X} {x}
    {B : G.X → LocalPhases}
    (hf : LocalDiffeoAt A G f x) (hr : RegularAt (B ∘ f) univ x) :
    RegularAt B univ (f x) := by
  rw [← hf.at_inv] at hr
  exact (hr.comp (hf.localDiffeoAt_inv.continuous.continuousWithinAt.tendsto_nhdsWithin
    (mapsTo_univ ..))).congr trivial
      ((hf.right.filter_mono nhdsWithin_le_nhds).fun_comp B)

/-- With boundary inverse line prescribed. -/
theorem addBackground_extend {M : Manifold.Collars.CollaredPiece n} {w : Frame (Inner M)}
    {p : Frame M.bd}
    {B : M.bd.X → LocalPhases}
    (hw : ∀ x, RegularFrameAt (Inner M) w x)
    (hc : Collared M w p) (hs : w =ᶠ[atInfinity M] 0)
    (hr : Regular B univ)
    (hg : CompatibleField .lifted M.bd B (makeField p 1))
    (hb : B =ᶠ[cocompact M.bd.X] 1) :
    ∃ L, Regular L univ ∧ CompatibleField .lifted (Inner M) L (makeField w 1) ∧
      L =ᶠ[atInfinity M] 1 ∧ ∀ᶠ z in nearBoundary M, L (M.body.innerCollar z) = B z.1 := by
  obtain ⟨C, hf, he⟩ := nearBoundary_extend M hb
  have tail : ∀ᶠ x in cocompact M.inside.X, RegularAt C univ x ∧
      CompatibleAt .lifted (Inner M) C (makeField w 1) univ x := by
    apply off_compact M
    · filter_upwards [near_atInfinity hf, near_atInfinity hs] with x hx hx'
      have eqC : (1 : M.inside.X → LocalPhases) =ᶠ[𝓝[univ] x] C := by
        rw [nhdsWithin_univ]
        exact hx.mono fun _ h => h.symm
      exact ⟨(regular_const 1 univ x trivial).congr trivial eqC,
        compatible_zero.congr trivial eqC (hx'.mono fun _ h => Fiber.ext h.symm rfl)⟩
    have ec : ∀ᶠ z in nearBoundary M, MatchesBoundary M (makeField p 1) (makeField w 1) z :=
      let ⟨_, hd⟩ := hc
      ⟨_, fun z hz => Fiber.ext (hd z hz) rfl⟩
    filter_upwards [near_nearBoundary he, near_nearBoundary ec] with z hz hz'
    have eqC : B ∘ Prod.fst =ᶠ[𝓝[univ] z] C ∘ M.body.innerCollar := by
      rw [nhdsWithin_univ]
      exact hz.mono fun _ h => h.symm
    have rr := hr.comp (show ContinuousOn Prod.fst (univ : Set (M.bd.X × OpenUnit))
      from continuous_fst.continuousOn) (mapsTo_univ ..)
    have he := strip_here M z
    refine ⟨regular_here he ((rr _ trivial).congr trivial eqC),
      compatible_rise (U := univ) he
        (by rw [nhdsWithin_univ,nhdsWithin_univ]; exact he.map) GaugeAt.refl ?_⟩
    have gf : CompatibleAt .lifted (CollarDomain M) (B ∘ Prod.fst)
        (gaugePull (CollarDomain M) Prod.fst 1 (makeField p 1)) univ z := by
      refine CompatibleAt.pull (W := univ) (hg z.1) smoothAt_fst (.of_forall fun _ => trivial) .refl
        (fun hm => ?_)
      rw [pullFrame_fst]
      exact ((hg z.1).regularFrame.surjective hm).comp (fun v => ⟨(v, 0), rfl⟩)
    exact gf.congr trivial eqC (hz'.mono fun _ h => h.symm)
  obtain ⟨L, r, g, e⟩ := addBackground_tail hw tail
  exact ⟨L, r, g, (e.filter_mono (atInfinity_le M)).trans hf,
    (((nearBoundary_tends M).eventually e).and he).mono fun _ hy => hy.1.trans hy.2⟩

def addBackground_boundary (G : Manifold.Collars.OrientedManifold 2)
    (p : FramedPoints G.toOpenManifold) :
    Boundary .lifted G.toOpenManifold where
  points := p
  phase := 1
  phases := (AddBackground.boundary (G := G) p).choose
  regularBackground := ⟨(AddBackground.boundary p).choose_spec.1, by simp⟩
  compatible := (AddBackground.boundary p).choose_spec.2.1
  trivialAtInfinity := by
    filter_upwards [(AddBackground.boundary (G := G) p).choose_spec.2.2,
      (spot_compact p).compl_mem_cocompact] with x hx hx'
    exact ⟨hx, Fiber.ext (not_not.mp hx') rfl⟩

variable {p : BoundaryPoints N} (a : Tangle N p)

private theorem solution :
    ∃ L, Regular L univ ∧ CompatibleField .lifted (Inner N) L (makeField a.w 1) ∧
      L =ᶠ[atInfinity N] 1 ∧ ∀ᶠ z in nearBoundary N, L (N.body.innerCollar z) =
        (addBackground_boundary N.orientedBoundary p).phases z.1 :=
  let d := addBackground_boundary N.orientedBoundary p
  addBackground_extend (regularFrameAt_tangle a) a.collar (tangle_trivialAtInfinity a)
    d.regularBackground.reg d.compatible (d.trivialAtInfinity.mono fun _ h => h.1)

def addBackground : Background .lifted N where
  boundary := addBackground_boundary N.orientedBoundary p
  phases := (solution a).choose
  regularBackground := ⟨(solution a).choose_spec.1, by simp⟩
  trivialAtInfinity := (solution a).choose_spec.2.2.1
  collar := (solution a).choose_spec.2.2.2

def addBackgroundDecoratedTangle : DecoratedTangle (addBackground a) where
  tangle := a
  phase := 1
  compatible := (solution a).choose_spec.2.1
  trivialAtInfinity := (tangle_trivialAtInfinity a).mono fun _ hx => Fiber.ext hx rfl
  collar :=
    let ⟨_, hd⟩ := a.collar
    ⟨_, fun z hz => Fiber.ext (hd z hz) rfl⟩

end

end OAI.Geometry.Skein.PhasedTangle
