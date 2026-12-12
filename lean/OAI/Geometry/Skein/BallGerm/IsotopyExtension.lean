import OAI.Geometry.Skein.BallDiagrams
import OAI.Geometry.Skein.BallGerm.MovingPoints

/-!
Local motions of framed germs extend to compactly supported ambient isotopies. Subdividing a path
relates the endpoints of a family of diagrams by isotopy and compression.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily PhasedTangle

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4}
    {L : W.X → LocalPhases} {D : BoundaryCondition h W}

variable {w : Frame W.toOpenManifold} {l r : List (LabeledBall K W)} {u v : Set W.X}

namespace AmbientIsotopy

abbrev Keeps (w : Frame W.toOpenManifold) (f : AmbientIsotopy W) :=
  ∀ t, pullFrame W.toOpenManifold (f.e t).f w = w

abbrev FixedNear (f : AmbientIsotopy W) (s : Set W.X) :=
  ∀ t, ∀ x ∈ s, (f.e t).f =ᶠ[𝓝 x] id

lemma keeps_refl : Keeps w (refl W) := fun _ => pullFrame_id w

lemma Keeps.symm {f : AmbientIsotopy W} (h : Keeps w f) : Keeps w f.symm :=
  fun t => pullFrame_inv (e := f.diffeomorphAt t) (h t)

lemma Keeps.trans {f g : AmbientIsotopy W} (hf : Keeps w f) (hg : Keeps w g) :
    Keeps w (f.trans g) := by
  intro t; funext x
  change pullFrame W.toOpenManifold ((g.e t).f ∘ (f.e t).f) w x = w x
  rw [← (LocalDiffeoAt.smoothAt ((f.e t).preservesOrientation.regular x)).pullFrame_comp
      (LocalDiffeoAt.smoothAt ((g.e t).preservesOrientation.regular _)), hg t, hf t]

lemma FixedNear.mono {f : AmbientIsotopy W} (h : f.FixedNear u) (sub : v ⊆ u) :
    f.FixedNear v := fun t x hx => h t x (sub hx)

lemma FixedNear.symm {f : AmbientIsotopy W} (h : f.FixedNear u) : f.symm.FixedNear u :=
  fun t _ hx => (h t _ hx).mono fun y hy =>
    (congrArg _ hy.symm).trans (f.left t y)

lemma FixedNear.trans {f g : AmbientIsotopy W} (hf : f.FixedNear u) (hg : g.FixedNear u) :
    (f.trans g).FixedNear u :=
  fun t _ hx => ((hf t _ hx).fun_comp (g.e t).f).trans (hg t _ hx)

lemma FixedNear.maps {f : AmbientIsotopy W} (h : f.FixedNear uᶜ) (t) : MapsTo (f.e t).f u u := by
  intro x hx
  by_contra hn
  exact hn (((f.e t).inj (h t _ hn).eq_of_nhds).symm ▸ hx)

lemma FixedNear.labeledGerms {k : List (LabeledGerm K W)} {f : AmbientIsotopy W}
    (h : f.FixedNear (centers k))
    (fit : ∀ i ∈ k, i.Fits w) (t) :
    k = k.map (LabeledGerm.map W (f.e t).f) :=
  (List.map_id k).symm.trans (List.map_congr_left (fun i hi =>
    (congrFun LabeledGerm.map_id i).symm.trans
      ((fit i hi).map_congr (h t _ ⟨_, hi, rfl⟩).symm)))

end AmbientIsotopy

open Metric

private def turn {b : ℝ} (g : RadialIsotopy b) : CompactIsotopy (TangleCategory.Euclidean 4) where
  f t := IsLocalDiffeomorph.diffeomorphOfBijective (g.positive t).regular (g.bij t)
  start := g.start
  smooth z := (g.smooth z).atPoint
  support := ⟨closedBall 0 b, isCompact_closedBall .., by
    intro t x hx
    exact g.outside t x (le_of_lt (by simpa using hx))⟩

private lemma collar {p : AmbientSpace → Prop}
    (h : ∀ x ∈ closedDisk 4, ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ b in 𝓝[>] (1 : ℝ), ∀ y ∈ closedBall 0 b, p y := by
  have n : ∀ᶠ b in 𝓝 (1 : ℝ), ∀ x ∈ closedDisk 4, p (b • x) := by
    refine (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun x hx => ?_
    have c := (continuousAt_fst (p := ((1 : ℝ), x))).smul continuousAt_snd
    exact c.eventually (by simpa using h x hx)
  filter_upwards [self_mem_nhdsWithin, n.filter_mono nhdsWithin_le_nhds] with b hb hn y hy
  have pos : 0 < b := lt_trans zero_lt_one hb
  have hx : b⁻¹ • y ∈ closedDisk 4 := by
    rw [closedDisk, mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr pos.le), inv_mul_le_iff₀ pos]
    simpa using hy
  rw [← smul_inv_smul₀ pos.ne' y]
  exact hn _ hx

private abbrev ExtendsOnBall {b : ℝ} (f : AmbientIsotopy W) (g : RadialIsotopy b)
    (i : LabeledBall K W) :=
  ∀ t, ∀ x ∈ closedDisk 4, (f.e t).f ∘ i.c =ᶠ[𝓝 x] i.c ∘ g.f t

private lemma ExtendsOnBall.center {b : ℝ} {f : AmbientIsotopy W} {g : RadialIsotopy b}
    {i : LabeledBall K W}
    (h : ExtendsOnBall f g i) (t) : (f.e t).f =ᶠ[𝓝 (i.c 0)] id :=
  have h0 : (0 : AmbientSpace) ∈ closedDisk 4 := mem_closedBall_self zero_le_one
  (localDiffeoAt_partialDiffeo i.c (i.covers h0)).lift
    ((h t 0 h0).trans ((g.inside t).fun_comp i.c))

private lemma compress_one {i : LabeledBall K W} (h : Cone i w) (op : IsOpen u) (sub : i.body ⊆ u) :
    ∀ᶠ b in 𝓝[>] (1 : ℝ), ∀ g : RadialIsotopy b,
      ∃ f : AmbientIsotopy W, AmbientIsotopy.Keeps w f ∧ f.FixedNear uᶜ ∧ ExtendsOnBall f g i := by
  have hc := collar (p := fun x => x ∈ i.c.source ∧ i.c x ∈ u ∧
      pullFrame (TangleCategory.Euclidean 4) i.c w x = i.lbl.boundaryLink.cone.frame x)
    (fun x hx => Eventually.and (i.c.open_source.mem_nhds (i.covers hx))
      (Eventually.and ((labeledBall_smooth i hx).continuous (op.mem_nhds (sub ⟨x, hx, rfl⟩))) (h x hx)))
  filter_upwards [hc] with b hb g
  have small : (turn g).Within (closedBall 0 b) :=
    ⟨_, Subset.rfl, isCompact_closedBall ..,
      fun t x hx => g.outside t x (le_of_lt (by simpa using hx))⟩
  obtain ⟨q, s, eqn⟩ := small.chart i.c (fun x hx => (hb x hx).1)
  let f := AmbientIsotopy.ofRoll W q

  have e t x (hx : x ∈ i.c.source) :
      (f.e t).f ∘ i.c =ᶠ[𝓝 x] i.c ∘ g.f t :=
    eventually_of_mem (i.c.open_source.mem_nhds hx) (eqn t)
  have hus : f.FixedNear (i.c '' closedBall 0 b)ᶜ :=
    fun t _ hx => (s.near.filter_mono (nhds_le_nhdsSet hx)).mono fun _ d => d t
  refine ⟨f, ?_, hus.mono (compl_subset_compl.mpr (by
            rintro _ ⟨x, hx, rfl⟩; exact (hb x hx).2.1)),
          fun t x hx => e t x (i.covers hx)⟩
  intro t; funext y
  by_cases hy : y ∈ i.c '' closedBall 0 b
  · obtain ⟨x, hx, rfl⟩ := hy
    have hx' : g.f t x ∈ closedBall 0 b := small.maps t hx
    have hi := localDiffeoAt_partialDiffeo i.c (hb x hx).1
    apply hi.cancel.mp
    rw [hi.smoothAt.pullFrame_comp (LocalDiffeoAt.smoothAt
          ((f.e t).preservesOrientation.regular _)),
        pullFrame_germ w (e t x (hb x hx).1),
        ← (LocalDiffeoAt.smoothAt ((g.positive t).regular x)).pullFrame_comp
          (localDiffeoAt_partialDiffeo i.c (hb _ hx').1).smoothAt,
        pullFrame_mono (hb _ hx').2.2,
        g.cone, (hb x hx).2.2]
  rw [pullFrame_germ w (hus t y hy), pullFrame_id]

private lemma compress_all (h : CompatibleBalls w l) (op : IsOpen u) (sub : balls l ⊆ u) :
    ∀ᶠ b in 𝓝[>] (1 : ℝ), ∀ g : RadialIsotopy b,
      ∃ f : AmbientIsotopy W, AmbientIsotopy.Keeps w f ∧ f.FixedNear uᶜ ∧ ∀ i ∈ l,
        ExtendsOnBall f g i := by
  have := locallyCompact W.toOpenManifold
  induction l generalizing u with
  | nil =>
    exact Eventually.of_forall fun _ _ =>
      ⟨_, AmbientIsotopy.keeps_refl, fun _ _ _ => .rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨hi, hl, d⟩ := CompatibleBalls.cons.mp h
    rw [balls_cons, union_subset_iff] at sub
    obtain ⟨v, cp, si, sv⟩ := exists_compact_between i.compact_body
      (op.sdiff (balls_compact l).isClosed)
      (fun x hx => ⟨sub.1 hx, disjoint_left.mp d hx⟩)
    have sl : balls l ⊆ u \ v :=
      fun _ hx => ⟨sub.2 hx, fun e => (sv e).2 hx⟩
    filter_upwards [compress_one hi isOpen_interior si,
      ih hl (op.sdiff cp.isClosed) sl] with b h1 h2 g
    obtain ⟨f, k, m, e⟩ := h1 g
    obtain ⟨f', k', m', e'⟩ := h2 g
    refine ⟨_, k.trans k', (m.mono ?_).trans (m'.mono ?_), ?_⟩
    · exact compl_subset_compl.mpr fun _ hx => (sv (interior_subset hx)).1
    · exact compl_subset_compl.mpr sdiff_subset
    intro j hj t x hx
    rcases List.mem_cons.mp hj with he|hj

    · subst j
      have hfix := m' t _ (fun hmem => hmem.2 (interior_subset
        (m.maps t (si (show i.c x ∈ i.body from ⟨_, hx, rfl⟩)))))
      exact (hfix.comp_tendsto ((LocalDiffeoAt.continuous
              ((f.e t).preservesOrientation.regular _)).comp
            (labeledBall_smooth i hx).continuous)).trans
        (e t x hx)
    · have hn : j.c x ∉ v := (sl (mem_balls.mpr ⟨_, hj, x, hx, rfl⟩)).2
      have hfix := m t (j.c x) (fun hm => hn (interior_subset hm))
      exact ((hfix.comp_tendsto (labeledBall_smooth j hx).continuous).fun_comp (f'.e t).f).trans
        (e' j hj t x hx)

theorem isolatedBall_compression : IsolatedBallCompression := by
  intro K W a h L l i r ha hi s hs
  obtain ⟨b, hb, run⟩ := ((eventually_mem_nhdsWithin).and
    (compress_one hi.cone finite_centers.isClosed.isOpen_compl
      (u := (centers (l ++ r))ᶜ) (fun _ hx => disjoint_left.mp hi.disjointCenters hx))).exists
  have h0 : (0 : AmbientSpace) ∈ closedDisk 4 := mem_closedBall_self zero_le_one
  obtain ⟨g, mg⟩ :=
    RadialIsotopy.exists_shrinkInto (show 1 < b from hb) ((labeledBall_smooth i h0).continuous hs)
  obtain ⟨f, k, m, e⟩ := run g
  have hush : f.FixedNear a.centers := by
    rw [GermDiagram.centers, hi.labeledGerms, centers_append, centers_cons]
    rw [centers_append, compl_compl] at m
    rintro t x (hx|rfl|hx)
    · exact m t x (Or.inl hx)
    · exact e.center t
    · exact m t x (Or.inr hx)

  refine ⟨f, ?_, hush.labeledGerms ha.fits, k⟩
  rintro _ ⟨x, hx, rfl⟩
  change ((f.e 1).f ∘ i.c) x ∈ s
  rw [(e 1 x hx).eq_of_nhds]
  exact mg hx

private lemma pairs_of_eq {P : LabeledBall K W → LabeledBall K W → Prop}
    (hp : ∀ i ∈ l, ∀ j ∈ r, toGerm i = toGerm j → P i j)
    (he : l.map toGerm = r.map toGerm) : List.Forall₂ P l r := by
  induction l generalizing r with
  | nil => cases r <;> cases he; exact .nil
  | cons i l ih =>
    cases r with
    | nil => cases he
    | cons j r =>
      obtain ⟨e, e'⟩ := List.cons.inj he
      exact .cons (hp i (by simp) j (by simp) e)
        (ih (fun a ha b hb => hp a (by simp [ha]) b (by simp [hb])) e')

private lemma fixedNear_exec {b : ℝ} {f : AmbientIsotopy W} {g : RadialIsotopy b}
    (h : ∀ i ∈ l, ExtendsOnBall f g i) : f.FixedNear (centers (l.map toGerm)) := by
  rintro t x ⟨i, hi, rfl⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact (h j hj).center t

theorem CompatibleBalls.align (hl : CompatibleBalls w l) (hr : CompatibleBalls w r)
    (eqn : l.map toGerm = r.map toGerm) :

    ∃ f : AmbientIsotopy W, AmbientIsotopy.Keeps w f ∧ f.FixedNear (centers (l.map toGerm)) ∧
      List.Forall₂ (LabelledBall.Reparametrization (f.e 1).f) l r := by
  have h : ∀ᶠ x in 𝓝 0, ∀ i ∈ l, ∀ j ∈ r, toGerm i = toGerm j → i.c x = j.c x := by
    apply (eventually_all_finite l.finite_toSet).mpr; intro i _
    apply (eventually_all_finite r.finite_toSet).mpr; intro j _
    exact eventually_all.mpr fun e => ChartGerm.mk_eq.mp (congrArg LabeledGerm.chartGerm e)
  obtain ⟨b, hb, hl', hr'⟩ := (eventually_mem_nhdsWithin.and
    ((compress_all hl isOpen_univ (subset_univ _)).and
     (compress_all hr isOpen_univ (subset_univ _)))).exists
  obtain ⟨g, mg⟩ := RadialIsotopy.exists_shrinkInto (show 1 < b from hb) h.eventually_nhds
  obtain ⟨f, k, _, e⟩ := hl' g
  obtain ⟨f', k', _, e'⟩ := hr' g
  refine ⟨_, k.trans k'.symm,
    (fixedNear_exec e).trans (eqn.symm ▸ (fixedNear_exec e').symm), pairs_of_eq ?_ eqn⟩
  intro i hi j hj he
  refine ⟨congrArg LabeledGerm.label he, ?_⟩
  intro x hx
  have agree : (f.e 1).f ∘ i.c =ᶠ[𝓝 x] (f'.e 1).f ∘ j.c := by
    refine (e i hi 1 x hx).trans (EventuallyEq.trans ?_ (e' j hj 1 x hx).symm)
    exact ((LocalDiffeoAt.continuous ((g.positive 1).regular x)).eventually (mg hx)).mono
      fun _ hy => hy i hi j hj he

  exact (agree.fun_comp (f'.symm.e 1).f).trans (Eventually.of_forall fun _ => f'.left 1 _)

end

end OAI.Geometry.Skein.BallGerm

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily PhasedTangle

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4}
    {L : W.X → LocalPhases} {D : BoundaryCondition h W}

namespace IsotopyExtensionProof

open scoped ContDiff

private lemma glue {X Y ι : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    {l : List ι} {b : ι → X} (nd : (l.map b).Nodup)
    (init : X → Y)
    (P : ι → (X → Y) → Prop) (loc : ∀ i g h, g =ᶠ[𝓝 (b i)] h → P i g → P i h)
    (hp : ∀ i ∈ l, ∃ g, P i g) : ∃ g, ∀ i ∈ l, P i g := by
  classical
  induction l with
  | nil => exact ⟨init,by simp⟩
  | cons i l ih =>
    obtain ⟨⟨g, hg⟩, hp⟩ := List.forall_mem_cons.mp hp
    obtain ⟨hn, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨h, hh⟩ := ih nd hp

    obtain ⟨s, hs, cs, sub⟩ := exists_mem_nhds_isClosed_subset
      ((l.map b).finite_toSet.isClosed.isOpen_compl.mem_nhds hn)
    refine ⟨s.piecewise g h, List.forall_mem_cons.mpr ⟨loc _ _ _ ?_ hg,
      fun j hj => loc _ _ _ ?_ (hh j hj)⟩⟩
    · exact eventually_of_mem hs (fun _ hx => (ite_eq_left hx).symm)
    · have n : b j ∉ s := fun hx => sub hx (List.mem_map.mpr ⟨_, hj, rfl⟩)
      exact eventually_of_mem (cs.isOpen_compl.mem_nhds n) (fun _ hx => (ite_eq_right hx).symm)

variable {p : ℝ} {i : ChartFamily K R W} {a : ℝ → GermDiagram K W}
    {l : List (ChartFamily K R W)}

abbrev family (h : PhaseMode) (L : W.X → LocalPhases) (a : ℝ → GermDiagram K W) :=
  DiagramFamily h R univ (fun _ => L) a

abbrev small (a : ℝ → GermDiagram K W) :=
  ∀ᶠ x in cocompact W.X, ∀ p q, (a p).field x = (a q).field x

private abbrev here_labeledGerm (i : ChartFamily K R W) (p : ℝ) :=
  LocalDiffeoAt (TangleCategory.Euclidean 4) W.toOpenManifold (i.c p) 0

private lemma labeledGerm_here (ha : family h L a) (showing : ChartsRepresent univ a l)
    (hi : i ∈ l) (p) : here_labeledGerm i p :=
  let fit := (ha.admissible p trivial).fits _ (showing.labeledGerm trivial hi)
  (fit.repr rfl).1.regular

def MovesCharts (p : ℝ) (i : ChartFamily K R W) (g : ℝ × W.X → W.X) : Prop :=
  ∀ᶠ z in 𝓝 (p, (0 : AmbientSpace)), g (z.1, i.c p z.2) = i.c z.1 z.2

private lemma MovesCharts.congr (hi : here_labeledGerm i p) {g h : ℝ × W.X → W.X}
    (hg : MovesCharts p i g) (e : g =ᶠ[𝓝 (p, i.center p)] h) : MovesCharts p i h :=
  (e.symm.comp_tendsto ((localDiffeoAt_id (A := R) (x := p)).prod hi |>.continuous)).trans hg

private lemma MovesCharts.base (hi : here_labeledGerm i p) {g : ℝ × W.X → W.X}
    (hg : MovesCharts p i g) : ∀ᶠ x in 𝓝 (i.center p), g (p, x) = x :=
  hi.lift ((continuousAt_const.prodMk continuousAt_id).eventually hg)

private lemma movesCharts_local {w : ℝ → Frame W.toOpenManifold}
    (hi : here_labeledGerm i p) (through : ConeFamily univ i w) :
    ∃ g, SmoothAt (R.prod W.toOpenManifold) W.toOpenManifold g (p, i.center p) ∧
      MovesCharts p i g := by
  let k (z : ℝ × W.X) := (z.1, hi.inv z.2)
  refine ⟨uncurry i.c ∘ k, ?_, ?_⟩
  · have sk :
        SmoothAt (R.prod W.toOpenManifold) (R.prod (TangleCategory.Euclidean 4)) k
          (p, i.center p) :=
      smoothAt_fst.pair (hi.localDiffeoAt_inv.smoothAt.comp (A := R.prod W.toOpenManifold) (x := (p, i.center p)) (f := Prod.snd) smoothAt_snd)

    apply SmoothAt.comp _ sk
    rw [show k (p, i.center p) = (p, 0) from Prod.ext rfl hi.at_inv]
    exact (through.smooth p trivial).smoothAt univ_mem
  · filter_upwards [continuousAt_snd.eventually hi.left] with z hz
    exact congrArg (i.c z.1) hz

private lemma exists_compactly_supported_isotopy (ha : family h L a)
    (showing : ChartsRepresent univ a l) (p : ℝ) :
    ∃ J, IsCompact J ∧
    ∃ g : ℝ → Diffeo W.toOpenManifold W.toOpenManifold,
      (g p : W.X → W.X) = id ∧
      (∀ q, ∀ x ∉ J, g q x = x) ∧
      SmoothDiffeoFamily R W.toOpenManifold W.toOpenManifold univ g p ∧
      ∀ i ∈ l, MovesCharts p i (fun z => g z.1 z.2) := by
  have := locallyCompact W.toOpenManifold
  have nd := (ha.admissible p trivial).distinctCenters
  rw [showing.labeledGerms p trivial, List.map_map] at nd
  have nd' := nd.map (show Injective (fun x => (p, x)) from fun _ _ e => congrArg Prod.snd e)
  rw [List.map_map] at nd'
  change (l.map (fun i => (p, i.center p))).Nodup at nd'
  let P (i : ChartFamily K R W) f := here_labeledGerm i p →
    SmoothAt (R.prod W.toOpenManifold) W.toOpenManifold f (p, i.center p) ∧ MovesCharts p i f
  have hp : ∀ i ∈ l, ∃ f, P i f := by
    intro i hi
    obtain ⟨f, hf⟩ := movesCharts_local (labeledGerm_here ha showing hi p) (showing.coneFamily i hi)
    exact ⟨f, fun _ => hf⟩

  obtain ⟨f, hf0⟩ := glue nd' Prod.snd P (fun i g h e hg hi =>
    ⟨(hg hi).1.congr e, (hg hi).2.congr hi e⟩) hp
  have hf := fun i hi => hf0 i hi (labeledGerm_here ha showing hi p)
  obtain ⟨J, cp, _, g, ge, out, sm, eqn⟩ := diffeoNearId_extend (P := R) (f := f)
    (show IsCompact (a p).centers from finite_centers.isCompact)
    isOpen_univ (subset_univ _) (mem_univ p)
    (by intro _ hx; obtain ⟨i,hi,rfl⟩ := (showing.mem_dot trivial).mp hx
        exact (hf i hi).1.smoothGermWithin)
    (by intro _ hx; obtain ⟨i,hi,rfl⟩ := (showing.mem_dot trivial).mp hx
        exact (hf i hi).2.base (labeledGerm_here ha showing hi p))
  simp only [fiberNhds, preimage_univ, nhdsWithin_univ] at eqn
  exact ⟨J, cp, g, funext ge, out, sm,
    fun i hi => (hf i hi).2.congr (labeledGerm_here ha showing hi p)
      (EventuallyEq.symm (eqn _ (showing.dot trivial hi)))⟩

variable {g : ℝ → Diffeo W.toOpenManifold W.toOpenManifold} {w : ℝ → Frame W.toOpenManifold}

private lemma MovesCharts.labeledGerms (hg : MovesCharts p i (fun z => g z.1 z.2)) :
    ∀ᶠ q in 𝓝 p, LabeledGerm.map W (g q) (i.labeledGerm p) = i.labeledGerm q := by
  filter_upwards [((continuousAt_id (x := p)).prodMk continuousAt_const).eventually
    (eventually_eventually_nhds.mpr hg)] with q hq
  exact LabeledGerm.ext (ChartGerm.mk_eq.mpr ((continuousAt_const.prodMk continuousAt_id).eventually
        hq)) rfl

private lemma MovesCharts.frame (hi : here_labeledGerm i p) (through : ConeFamily univ i w)
    (hg : MovesCharts p i (fun z => g z.1 z.2)) :
    ∀ᶠ z in 𝓝 (p, i.center p), pullFrame W.toOpenManifold (g z.1) (w z.1) z.2 = w p z.2 := by
  have c := through.cone p trivial
  simp only [preimage_univ, nhdsWithin_univ] at c
  refine ((localDiffeoAt_id (A := R) (x := p)).prod hi).lift ?_

  filter_upwards [eventually_eventually_nhds.mpr hg, c,
    continuousAt_snd.eventually hi.near,
    (continuousAt_const.prodMk continuousAt_snd).eventually c]
    with z e cz ih cp
  change pullFrame W.toOpenManifold (g z.1) (w z.1) (i.c p z.2) = w p _
  have eqn : (g z.1) ∘ i.c p =ᶠ[𝓝 z.2] i.c z.1 :=
    (continuousAt_const.prodMk continuousAt_id).eventually e
  apply ih.cancel.mp
  rw [ih.smoothAt.pullFrame_comp (localDiffeoAt_diffeo (g z.1) _).smoothAt, pullFrame_germ _ eqn]
  exact cz.trans cp.symm

def TransportsFrame (a : ℝ → GermDiagram K W) (p q : ℝ)
    (g : Diffeo W.toOpenManifold W.toOpenManifold) :=
  pullFrame W.toOpenManifold g (a q).w = (a p).w ∧
    (a p).labeledGerms.map (LabeledGerm.map W g) = (a q).labeledGerms

lemma TransportsFrame.symm {g : Diffeo W.toOpenManifold W.toOpenManifold} {q}
    (h : TransportsFrame a p q g) :
    TransportsFrame a q p g.symm := by
  refine ⟨pullFrame_inv h.1, ?_⟩
  have e : g.symm ∘ g = id := funext g.symm_apply_apply
  rw [← h.2, List.map_map, ← LabeledGerm.map_comp, e, LabeledGerm.map_id, List.map_id]

lemma TransportsFrame.trans {f g : Diffeo W.toOpenManifold W.toOpenManifold} {q t}
    (hf : TransportsFrame a p q f) (hg : TransportsFrame a q t g) :
    TransportsFrame a p t (f.trans g) := by
  constructor

  · funext x
    change pullFrame W.toOpenManifold (g ∘ f) _ x = _
    rw [← (localDiffeoAt_diffeo f x).smoothAt.pullFrame_comp (localDiffeoAt_diffeo g _).smoothAt,
        hg.1, hf.1]
  · rw [← hg.2, ← hf.2, List.map_map, ← LabeledGerm.map_comp]; rfl

private lemma trim {P : ℝ → W.X → Prop} {J S : Set W.X}
    (cp : IsCompact J) (far : ∀ q, ∀ x ∉ J, P q x)
    (hs : S.Finite) (near : ∀ x ∈ S, ∀ᶠ z in 𝓝 (p, x), P z.1 z.2) :
    ∃ T, IsCompact T ∧ T ⊆ Sᶜ ∧ ∀ᶠ q in 𝓝 p, ∀ x ∉ T, P q x := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨_,cp,by simp,Eventually.of_forall far⟩
  | @insert x S _ _ ih =>
    obtain ⟨T, c, sub, h⟩ := ih (fun _ hx => near _ (Or.inr hx))
    have n := near x (mem_insert ..)
    rw [nhds_prod_eq] at n
    obtain ⟨u, hu, v, hv, e⟩ := mem_prod_iff.mp n
    have hm := mem_interior_iff_mem_nhds.mpr hv
    refine ⟨T \ interior v, c.diff isOpen_interior, ?_, ?_⟩
    · rintro y ⟨hT,no⟩ (rfl|hy)
      · exact no hm
      · exact sub hT hy
    · filter_upwards [hu, h] with q hq h y hy
      by_cases w : y ∈ interior v
      · exact e (show (q, y) ∈ u ×ˢ v from ⟨hq, interior_subset w⟩)
      · exact h _ (fun j => hy ⟨j, w⟩)

theorem local_transport (ha : family h L a) (hs : small a) (p : ℝ) :
    ∃ J, IsCompact J ∧ ∃ g : ℝ → Diffeo W.toOpenManifold W.toOpenManifold,
      (∀ q, ∀ x ∉ J, g q x = x) ∧
      ∀ᶠ q in 𝓝 p, SmoothDiffeoFamily R W.toOpenManifold W.toOpenManifold univ g q ∧
        TransportsFrame a p q (g q) := by
  obtain ⟨l, showing⟩ := ha.chartsRepresent
  obtain ⟨J, c, g, gp, out, flex, lines⟩ := exists_compactly_supported_isotopy ha showing p
  obtain ⟨U, cU, sU⟩ := mem_cocompact.mp hs
  let b q := pullFrame W.toOpenManifold (g q) (a q).w
  have bp : b p = (a p).w := by unfold b; rw [gp,pullFrame_id]
  obtain ⟨T, cT, t, eqn⟩ : ∃ T, IsCompact T ∧ T ⊆ (a p).centersᶜ ∧
      ∀ᶠ q in 𝓝 p, ∀ x ∉ T, b q x = (a p).w x := by
    apply trim (c.union cU) _ finite_centers
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := (showing.mem_dot trivial).mp hx
      exact (lines i hi).frame (labeledGerm_here ha showing hi p) (showing.coneFamily i hi)
    · intro q x hx
      have e : (g q : W.X → W.X) =ᶠ[𝓝 x] id :=
        eventually_of_mem (c.isClosed.isOpen_compl.mem_nhds
          (fun hm => hx (Or.inl hm))) (fun _ hm => out q _ hm)

      unfold b; rw [pullFrame_germ _ e, pullFrame_id]
      exact congrArg Fiber.frame (sU (fun hm => hx (Or.inr hm)) q p)
  have thick := ha.admissible p trivial
  have pair :
      NormalDisplacement.FramePairAt R W.toOpenManifold T (a p).centersᶜ
        (fun _ => (a p).w) b univ p :=
    { mem := trivial
      equal := bp.symm
      regularFrameAtL := fun x hx => (thick.phaseCompatible x hx).regularFrame.family
      regularFrameAtR := by
        intro x hx
        apply (flex.fiber trivial x).pull
        change RegularFamilyAt R W.toOpenManifold univ (fun q => (a q).w) (p, g p x)
        rw [gp]
        exact (ha.phaseCompatible p trivial x hx).regularFrame
      fixed := (eqn.filter_mono nhdsWithin_le_nhds).mono fun _ h _ hx => (h _ hx).symm }
  let : T2Space R.X := inferInstanceAs (T2Space ℝ)
  let : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  obtain ⟨V, cV, v, d, off, _, fix⟩ := ambient_motion
    (P := R) (a := fun _ => (a p).w) (b := b) (α := fun _ => 1)
    (D := {p}) isClosed_singleton (fun _ : Unit => isClosed_univ) cT
    finite_centers.isClosed.isOpen_compl t (by rintro _ _ ⟨rfl, _⟩; exact pair)
    (fun _ _ _ => (smoothAt_const _).smoothGermWithin)
  refine ⟨_, cV.union c, fun q => (d q).trans (g q), ?_, ?_⟩
  · intro q x hx
    exact (congrArg _ (off q x (fun hm => hx (Or.inl hm)))).trans
      (out q x (fun hm => hx (Or.inr hm)))

  have pins : ∀ᶠ q in 𝓝 p, ∀ i ∈ l, LabeledGerm.map W (g q) (i.labeledGerm p) = i.labeledGerm q :=
    (eventually_all_finite l.finite_toSet).mpr fun i hi => (lines i hi).labeledGerms
  have fix := fix () p ⟨rfl, trivial⟩
  have flex' := flex.near c (Eventually.of_forall out)
  rw [nhdsWithin_univ] at fix flex'
  filter_upwards [fix, flex', pins] with q hd hg pins
  refine ⟨hd.1.trans hg trivial, ?_, ?_⟩
  · funext x
    change pullFrame W.toOpenManifold (g q ∘ d q) _ x = _
    rw [← (localDiffeoAt_diffeo (d q) x).smoothAt.pullFrame_comp (localDiffeoAt_diffeo
          (g q) _).smoothAt]
    exact congrFun (hd.2 rfl) x
  · have ge : (a p).labeledGerms.map (LabeledGerm.map W (g q)) = (a q).labeledGerms := by
      rw [showing.labeledGerms p trivial, showing.labeledGerms q trivial, List.map_map]
      exact List.map_congr_left pins
    refine Eq.trans (List.map_congr_left ?_) ge
    intro i hi
    apply (thick.fits i hi).map_congr
    exact eventually_of_mem (cV.isClosed.isOpen_compl.mem_nhds (show i.center ∉ V from
      fun hm => v hm ⟨i, hi, rfl⟩)) (fun _ hx => congrArg _ (off q _ hx))

private lemma diagramFamily_path (ha : family h L a) (hs : small a)
    {J : Set W.X} (c : IsCompact J)
    (out : ∀ q, ∀ x ∉ J, g q x = x)
    {s : Set ℝ} (cv : Convex ℝ s)
    (run : ∀ q ∈ s, SmoothDiffeoFamily R W.toOpenManifold W.toOpenManifold univ g q ∧
        TransportsFrame a p q (g q))
    {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) :
    AmbientMotion h L (a u) (a v) := by
  let r t := (1-Real.smoothTransition t)*u + Real.smoothTransition t * v
  have r0 : r 0 = u := by simp [r]
  have r1 : r 1 = v := by simp [r]
  have sr : ContDiff ℝ ∞ r :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  have sm t : SmoothAt R R r t := smoothAt_of_global sr.contMDiff _
  have rs (t) : r t ∈ s :=
    cv hu hv (sub_nonneg.mpr (Real.smoothTransition.le_one t))
      (Real.smoothTransition.nonneg t) (by ring)
  let d (t : ℝ) := (g u).symm.trans (g (r t))
  let f := AmbientIsotopy.along W d
    (funext fun x => by change g (r 0) _ = x; rw [r0]; exact (g u).apply_symm_apply _)
    (fun t => (SmoothDiffeoFamily.const _).trans
      ((run _ (rs t)).1.reparam (sm t).smoothGermWithin trivial (Eventually.of_forall fun _ => trivial)) trivial)
    ⟨_, c, fun t x hx => (congrArg _ (fixed_inv _ (out u x hx))).trans (out _ x hx)⟩

  have e (t) : TransportsFrame a (r 0) (r t) (d t) := by
    rw [r0]; exact (run u hu).2.symm.trans (run _ (rs t)).2
  exact ⟨f, a ∘ r,
    { diagramFamily := ha.reparam ⟨mapsTo_univ .., fun t _ => (sm t).smoothGermWithin⟩
      small := hs.mono fun _ h _ => h _ _
      labeledGerms := fun t => (e t).2.symm
      frame := fun t => (e t).1 },
    congrArg a r0, congrArg a r1⟩

lemma chain (ha : family h L a) (hs : small a) (x y : ℝ) :
    Relation.ReflTransGen (AmbientMotion h L) (a x) (a y) := by
  let P x y := Relation.ReflTransGen (AmbientMotion h L) (a x) (a y)
  refine (isPreconnected_univ.induction₂ (fun x y => P x y ∧ P y x) ?_
    (fun _ _ _ _ _ _ h k => ⟨h.1.trans k.1, k.2.trans h.2⟩)
    (fun _ _ _ _ h => ⟨h.2, h.1⟩) (mem_univ x) (mem_univ y)).1
  intro p _
  obtain ⟨J, c, g, out, h⟩ := local_transport ha hs p
  obtain ⟨ε, pos, sub⟩ := (Metric.mem_nhds_iff (x := (p : ℝ))).mp h
  rw [nhdsWithin_univ]
  filter_upwards [Metric.ball_mem_nhds p pos] with q hq
  have hp := Metric.mem_ball_self (x := p) pos
  exact ⟨.single (diagramFamily_path ha hs c out (convex_ball p ε) (p := p)
        (fun _ hx => sub hx) hp hq),
    .single (diagramFamily_path ha hs c out (convex_ball p ε) (p := p) (fun _ hx => sub hx) hq hp)⟩

end IsotopyExtensionProof

theorem isotopy_extension : IsotopyExtension := by
  rintro K W h L _ _ ⟨a, rfl, rfl, ha, hs⟩
  have sr (t) : SmoothAt R R Real.smoothTransition t :=
    smoothAt_of_global Real.smoothTransition.contDiff.contMDiff _
  have rs (t) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have fam : IsotopyExtensionProof.family h L (a ∘ Real.smoothTransition) :=
    ha.reparam ⟨fun t _ => rs t, fun t _ => (sr t).smoothGermWithin⟩
  simpa using IsotopyExtensionProof.chain fam
    (hs.mono fun _ h p q => (h _ (rs p)).trans (h _ (rs q)).symm) 0 1

theorem isotopyAndCompression : IsotopyAndCompression :=
  ⟨isotopy_extension, isolatedBall_compression⟩

end

end OAI.Geometry.Skein.BallGerm
