import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.GeneralPosition

/-!
Compactly supported families of ambient diffeomorphisms act on plots by pushforward and pullback.
-/

/-! Perturbing the loose part of a term, away from seams. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

abbrev AmbientMaps (M : Manifold.Collars.CollaredPiece 2) := ℝ → M.inside.X → M.inside.X

structure AmbientDiffeos (f : AmbientMaps M) : Prop where
  bij c : Bijective (f c)
  localDiffeoAt c z : LocalDiffeoAt (Inner M) (Inner M) (f c) z

def PullsBack (f : AmbientMaps M) (u v : Profile M) :=
  ∀ c, TangleCategory.pullFrame (Inner M) (f c) (v c) = u c

variable {f : AmbientMaps M} {u v : Profile M}

lemma PullsBack.unique (b : PullsBack f u v) (s : AmbientDiffeos f) {w} (d : PullsBack f u w) :
    v = w := by
  funext c y
  obtain ⟨z, rfl⟩ := (s.bij c).2 y
  exact (s.localDiffeoAt c z).cancel.mp (congrFun ((b c).trans (d c).symm) z)

lemma PullsBack.is_zero (b : PullsBack f u v) (s : AmbientDiffeos f) (c z) :
    v c (f c z) = 0 ↔ u c z = 0 := by
  rw [← b c]
  exact ((s.localDiffeoAt c z).cancel (b' := 0)).symm

lemma PullsBack.same (b : PullsBack f u v) {c z} (e : f c =ᶠ[𝓝 z] id) :
    v c z = u c z := by rw [← b c,pullFrame_germ _ e,pullFrame_id]

lemma PullsBack.vanishes (b : PullsBack f u v) (s : AmbientDiffeos f) {c} (e : u c = 0) :
    v c = 0 := by
  funext y
  obtain ⟨z, rfl⟩ := (s.bij c).2 y
  exact (b.is_zero s c z).mpr (congrFun e z)

lemma AmbientDiffeos.pullsBack (s : AmbientDiffeos f) (u : Profile M) : ∃ v, PullsBack f u v := by
  let e c := (Equiv.ofBijective _ (s.bij c)).symm
  refine ⟨fun c => TangleCategory.pullFrame (Inner M) (e c) (u c), fun c => funext fun z => ?_⟩
  have h : (e c) ∘ f c =ᶠ[𝓝 z] id :=
    .of_forall (Equiv.symm_apply_apply _)
  rw [(s.localDiffeoAt c z).smoothAt.pullFrame_comp ((s.localDiffeoAt c z).of_left h).smoothAt,
      pullFrame_germ _ h, pullFrame_id]

structure CompactlySupportedFamily (K : Set (P × M.inside.X)) (f : P → AmbientMaps M) : Prop where
  cp : IsCompact K
  ambientDiffeos p : AmbientDiffeos (f p)
  fixed : ∀ z : P × M.inside.X, z ∉ K → ∀ c, f z.1 c z.2 = z.2
  fibers c : ∀ᶠ q in Cylinder.plotFilter P.s, ∀ z : q.P.X × M.inside.X, z.1 ∈ q.s →
    FiberwiseDiffeoAt q.P (Inner M) (Inner M) (fun w => f (q.r w.1) c w.2) q.s z

variable {K : Set (P × M.inside.X)} {f : P → AmbientMaps M}

lemma CompactlySupportedFamily.germ (r : CompactlySupportedFamily K f) {p y} (n : (p, y) ∉ K) (c) :
    f p c =ᶠ[𝓝 y] id :=
  (((continuous_const.prodMk continuous_id).continuousAt).eventually
    (r.cp.isClosed.isOpen_compl.eventually_mem n)).mono fun _ m => r.fixed _ m c

lemma CompactlySupportedFamily.regularOp {s : P → WeightedTangle.Site M}
    {a : ∀ p, ColoredTangle (s p)}
    (r : CompactlySupportedFamily K f) (ha : ColoredTanglePlot a) :
    ∃ b : ∀ p, ColoredTangle (s p), ColoredTanglePlot b ∧ ∀ p, PullsBack (f p) (a p).profile
      (b p).profile := by
  choose v burn using fun p => (r.ambientDiffeos p).pullsBack (a p).profile
  let u (p : P) (c : ℝ) : Field (Inner M) := fun y => ⟨v p c y, 1⟩
  have far : ∀ᶠ y in cocompact M.inside.X, ∀ p c, u p c y = ((a p).fiber c).field y :=
    eventually_of_mem (r.cp.image continuous_snd).compl_mem_cocompact fun y n p c =>
      Fiber.ext ((burn p).same (r.germ (y := y) (fun k => n ⟨_, k, rfl⟩) c))
        (((a p).fiber c).compatible y |>.unphased rfl).symm
  let act p c := realizeNear (a := u p c) (fun y => ⟨by
      obtain ⟨z, rfl⟩ := ((r.ambientDiffeos p).bij c).2 y
      apply ((r.ambientDiffeos p).localDiffeoAt c z).regular_of_pullback
      change RegularFrameAt _ (TangleCategory.pullFrame _ _ (v p c)) z
      rw [burn p c]
      exact (((a p).fiber c).compatible z).regularFrame, fun _ => rfl, by simp⟩)
    ((a p).fiber c) (far.mono fun _ h => h p c)

  have few : UniformlyFiniteWeights v := by
    change ∀ᶠ c in cofinite, _ = 0
    filter_upwards [ha.2.zero] with c e
    exact funext fun p => (burn p).vanishes (r.ambientDiffeos p) (e p)
  refine ⟨fun p => ⟨act p, few.zero.mono fun _ h => h p⟩, ⟨fun c => ?_, few⟩, burn⟩
  apply Cylinder.act_plotFilter.mpr
  filter_upwards [r.fibers c, Cylinder.act_plotFilter.mp (ha.1 c)] with q F b
  apply b.of_near (far.mono fun _ h p _ => h _ _)
  rintro ⟨p, y⟩ hp
  refine ⟨?_, fun _ => rfl, by simp⟩
  obtain ⟨z, rfl⟩ := ((r.ambientDiffeos (q.r p)).bij c).2 y
  exact (F (p, z) hp).regularFamily_of_pullback (((b.compatible (p, z) hp).regularFrame).congr
    (.of_forall fun _ => (congrFun (burn _ c) _).symm))

def zip (j : Q ⟶ P) (z : Q × M.inside.X) := (j z.1, z.2)

lemma CompactlySupportedFamily.reindex (r : CompactlySupportedFamily K f) (j : Q ⟶ P) :
    CompactlySupportedFamily (zip j ⁻¹' K) (fun p => f (j p)) where
  cp := by
    have : CompactSpace Q := isCompact_iff_compactSpace.mp Q.cell.compact
    exact (isCompact_univ.prod (r.cp.image continuous_snd)).of_isClosed_subset
      (r.cp.isClosed.preimage
        (((continuous_iff_continuousAt.mpr (tendsto_prismMap j)).comp continuous_fst).prodMk continuous_snd))
      (fun _ m => ⟨trivial, _, m, rfl⟩)
  ambientDiffeos _ := r.ambientDiffeos _
  fixed _ e := r.fixed _ e
  fibers c := (Cylinder.plotFilter_reindex (Topology.Prism.piecewiseLinear j)).eventually (r.fibers c)

local instance halfGermNeBot (p : P) : NeBot (halfGerm p) := by
  have : NeBot (comap (Subtype.val : OpenUnit → ℝ) (𝓝 0)) := by
    apply comap_neBot
    intro v hv
    obtain ⟨x, vx, k⟩ := mem_closure_iff_nhds.mp
      (show (0 : ℝ) ∈ closure (Ioo 0 1) by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.mpr zero_le_one)
      v hv
    exact ⟨⟨x, k⟩, vx⟩
  unfold halfGerm
  infer_instance

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}

lemma CompactlySupportedFamily.admissibleOp [Finite I] {A : ∀ p, ColoredOp (t p) (s p)}
    (r : CompactlySupportedFamily K f) (h : ColoredOpPlot A) (u : ∀ y ∈ K, free A y.1 y.2) :
    ∃ B : ∀ p, AdmissibleOp (t p) (s p), AdmissibleOpPlot B ∧
      ∀ p, PullsBack (f p) (A p).profile (B p).profile ∧ (B p).placements = (A p).placements := by
  choose a v using fun i => (h.dom i).realizable
  let g p i := (a i p).toColoredTangle
  obtain ⟨b, bpp, burn⟩ := r.regularOp (h.regularOp (a := g) v)
  have cold (p) {y} (m : y ∉ Exterior (A p).placements) : (p, y) ∉ K :=
    fun k => m (u _ k).self_of_nhds
  let S (p) : Sample (t p) (s p) := {
    e := (A p).placements
    disjoint_ranges := (A p).placements_eq 0 ▸ ((A p).fiber 0).disjoint_ranges
    nondegenerateInputs := (A p).nondegenerateInputs

    x := g p
    z := b p
    read i c := by
      rw [← (A p).see i (g p) c]
      exact funext fun _ => pullFrame_mono ((burn p).same
        (r.germ (cold p ((A p).occupy i _)) c)) }
  let D p := (S p).coloredOp
  have tilt p : PullsBack (f p) (A p).profile (D p).profile := by
    intro c
    funext y
    by_cases m : y ∈ Exterior (A p).placements
    · have mf : f p c y ∈ Exterior (A p).placements := by
        by_contra n
        have e : f p c y = y := ((r.ambientDiffeos p).bij c).1 (r.fixed _ (cold p n) c)
        exact n (by rw [e]; exact m)
      exact ((pullFrame_mono (indicator_of_mem mf _)).trans (congrFun (burn p c) y)).trans
        ((A p).exterior _ _ m)
    rw [pullFrame_germ _ (r.germ (cold p m) c), pullFrame_id, (A p).erased c m,
      (D p).erased c (show y ∉ Exterior (D p).placements from m)]
  suffices d : ColoredOpPlot D from ⟨fun p => ⟨_, d.pt p⟩, d, fun p => ⟨tilt p, rfl⟩⟩
  apply Sample.plot h.dom h.cod h.place v bpp
  intro p
  have splice {w c} (e : Seam A p w c) (n : (p, w p 0) ∉ K) :
      Seam D p w c := by
    refine ⟨e.plot, e.localDiffeoAt, e.cut, ?_, e.sides⟩
    filter_upwards [e.plot.tendsto_graph.eventually (r.cp.isClosed.isOpen_compl.eventually_mem n),
      e.through] with z m a i d
    exact (pullFrame_mono ((tilt _).same (r.germ m d))).trans (a i d)

  refine ⟨?_, (h.clear p).output, ?_⟩
  · intro i l a
    rcases (h.clear p).input i l a with w|⟨g,e,t⟩
    · exact Or.inl w
    refine Or.inr ⟨_, splice e (fun k => ?_), t⟩
    obtain ⟨z, q, m⟩ := (t.2.2.and ((halfGerm_inc p (l p).out).eventually
      (e.plot.tendsto_graph.eventually (u _ k)))).exists
    exact m (mem_iUnion.mpr ⟨i, _, q⟩)
  · intro c y a m
    by_cases k : (p, y) ∈ K
    · exact Or.inl (u _ k)
    have e := (tilt p).same (r.germ k c)
    rcases (h.clear p).free_or_seam c y a (fun j => m (e.trans j)) with h|⟨_,w,rfl⟩
    · exact Or.inl h
    exact Or.inr ⟨_, splice w k, rfl⟩

structure PushesForward {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (f : AmbientMaps M) (x y : Term X False t s) : Prop where
  pullsBack : PullsBack f x.profile y.profile
  marks : y.marks = x.marks
  e : y.placements = x.placements

lemma PushesForward.unique {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {f : AmbientMaps M} {x y z : Term X False t s}
    (h : PushesForward f x y) (p : AmbientDiffeos f) (k : PushesForward f x z) : y = z :=
  Term.ext (h.pullsBack.unique p k.pullsBack) (h.marks.trans k.marks.symm)
    (congrFun (h.e.trans k.e.symm))

lemma PushesForward.same {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {f : AmbientMaps M} {x y : Term X False t s} (h : PushesForward f x y)
    (e : ∀ c z, f c z = z) : y = x :=
  Term.ext (funext fun _ => funext fun _ => h.pullsBack.same (.of_forall (e _))) h.marks
    (congrFun h.e)

variable {x : ∀ p, Term X False (t p) (s p)}

lemma field_zip (j : Q ⟶ P) : zip j ⁻¹' field x ⊆ field (fun p => x (j p)) := by
  rintro ⟨p, z⟩ m
  exact mem_interior_iff_mem_nhds.mpr
    ((((tendsto_prismMap j p).comp (continuous_fst.continuousAt (x := (p, z)))).prodMk_nhds continuous_snd.continuousAt)
      (mem_interior_iff_mem_nhds.mp m))

lemma CompactlySupportedFamily.pushesForward' (r : CompactlySupportedFamily K f) (h : TermPlot x)
    (u : K ⊆ field x) :
    ∃ y, TermPlot y ∧ ∀ p, PushesForward (f p) (x p) (y p) := by
  obtain ⟨d, A, a, l⟩ := h
  have := (x P.point).finite
  obtain ⟨B, b, c⟩ := r.admissibleOp a fun z m =>
    eventually_of_mem (mem_interior_iff_mem_nhds.mp (u m))
      fun y => (outside_represents (l y.1) y.2).mp
  refine ⟨_, TermPlot.write b (fun _ => False.elim), fun p => ⟨?_, ?_, ?_⟩⟩
  · rw [← (l p).profile]; exact (c p).1
  · rw [← (l p).marks]
    change range (Presentation.mark _) = _
    unfold Presentation.mark
    rw [(c p).2]

  · funext i
    exact (congrFun (c p).2 (.inl i)).trans ((l p).placements i)

lemma CompactlySupportedFamily.pushesForward (r : CompactlySupportedFamily K f) (h : Plot x)
    (u : K ⊆ field x) :
    ∃ y, Plot y ∧ ∀ p, PushesForward (f p) (x p) (y p) := by
  have step : ∀ p, ∀ᶠ l in LocalReparam.net p,
      ∃ z, TermPlot z ∧ ∀ q, PushesForward (f (l.map q)) (x (l.map q)) (z q) :=
    fun p => (h p).mono fun l g =>
      (r.reindex l.map).pushesForward' g (fun _ m => field_zip l.map (u m))
  choose y a using show ∀ p, ∃ z, PushesForward (f p) (x p) z by
    intro p
    obtain ⟨l, z, _, b⟩ := (step p).exists
    rw [← l.fix.self_of_nhds]
    exact ⟨_, b p⟩
  refine ⟨y, fun p => ?_, a⟩
  filter_upwards [step p] with l m
  obtain ⟨z, k, b⟩ := m
  rw [← funext fun q => (b q).unique (r.ambientDiffeos _) (a _)]
  exact k

lemma launchCompactlySupportedFamily {F : P.E → AmbientMaps M} (k : IsCompact K)
    (spark : ∀ p : P, AmbientDiffeos (F p.val))
    (fixed : ∀ z : P × M.inside.X, z ∉ K → ∀ c, F z.1.val c z.2 = z.2)
    (hsmooth : ∀ (p : P) c y, SmoothAt ((vec P.E).prod (Inner M)) (Inner M)
      (fun z => F z.1 c z.2) (p.val, y)) :
    CompactlySupportedFamily K (fun p => F p.val) := by
  refine ⟨k, spark, fixed, fun c => Cylinder.plotFilter_iff.mpr (.of_forall fun _ q e z m =>
    ⟨m, ?_, (spark (q.r z.1)).localDiffeoAt c z.2⟩)⟩
  have a : SmoothGermWithin (q.P.prod (Inner M)) (vec P.E) (fun z => (q.r z.1).val)
      (Prod.fst ⁻¹' q.s) z :=
    SmoothGermWithin.comp (x := z) (e.smooth _ m) smoothAt_fst.smoothGermWithin m self_mem_nhdsWithin
  exact SmoothAt.compOn (x := z) (A := q.P.prod (Inner M)) (B := (vec P.E).prod (Inner M))
    (g := fun z => F z.1 c z.2) (f := fun z => ((q.r z.1).val, z.2))
    (hsmooth _ c _) (a.pair smoothAt_snd.smoothGermWithin) m

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
