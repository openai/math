import Mathlib.Topology.IsLocalHomeomorph
import OAI.Geometry.Skein.Projection.ConeSwap
import OAI.Geometry.Skein.Projection.FramingNumber

/-!
Present conical surfaces by input and output charts and transport their maps along equivalences of
charts.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

section lists
variable {A B : Type*} {R : A→B→Prop} {S : B→A→Prop} {l : List A} {r : List B}

lemma forall₂_flip (e : ∀a b, R a b→S b a) (h : List.Forall₂ R l r) : List.Forall₂ S r l := by
 induction h with
 | nil=>exact .nil
 | cons u _ v=>exact .cons (e _ _ u) v

lemma forall₂_exists_right(h : List.Forall₂ R l r) : ∀a ∈ l, ∃b ∈ r, R a b := by
 induction h with
 | nil=>simp
 | cons a _ ih =>
   intro x y
   rcases List.mem_cons.mp y with rfl|b
   · exact ⟨_, List.mem_cons_self, a⟩
   obtain ⟨_, j, k⟩ := ih _ b;exact ⟨_, List.mem_cons_of_mem _ j, k⟩

lemma forall₂_exists_left(h : List.Forall₂ R l r) : ∀b ∈ r, ∃a ∈ l, R a b :=
  forall₂_exists_right (forall₂_flip (S := fun b a => R a b) (fun _ _ => id) h)

lemma forall₂_refl (R : A→A→Prop) {l : List A}
   (e : ∀a ∈ l, R a a) : List.Forall₂ R l l := by
 induction l with
 | nil=>exact .nil
 | cons _ _ ih=>exact .cons (e _ List.mem_cons_self) (ih (fun _ i=>e _ (List.mem_cons_of_mem _ i)))

lemma map_eq_of_forall₂ {C : Type*} (h : List.Forall₂ R l r) (f : A→C) (g : B→C)
    (k : ∀a b, R a b→ f a = g b) :
  l.map f = r.map g := by
  induction h with
  | nil=>rfl
  | cons a _ ih=>rw[List.map_cons,List.map_cons,k _ _ a,ih]

end lists

abbrev AvoidsVertices (l : List ConeChart) (x : SpaceTime) := ∀i ∈ l, x ≠ ConeChart.vertex i

structure MatchesCharts(f : AmbientHomeomorph) (l r : List ConeChart) (N M : ConeChart) : Prop where
 inputs : List.Forall₂ (ConeChart.Matches f) l r
 output_eq : N.link = M.link
 agreesAtInfinity : f ∘ M.chart =ᶠ[cocompact SpaceTime] N.chart
 locallyInvertible : ∀x, AvoidsVertices r x→LocallyInvertible f x

variable {N M Q' : ConeChart} {l s r : List ConeChart} {W Y Z : FramedSurface}
  {f g : AmbientHomeomorph}

namespace MatchesCharts

lemma avoidsVertices (h : MatchesCharts f l r N M) (x) :
    AvoidsVertices l (f x) ↔ AvoidsVertices r x := by
 constructor
 · intro i k u w; obtain ⟨_, a, b⟩ := forall₂_exists_left h.inputs _ u
   exact i _ a (w.symm ▸ b.base)
 · intro i k u w; obtain ⟨_, a, b⟩ := forall₂_exists_right h.inputs _ u
   exact i _ a (f.injective (w.trans b.base.symm))

lemma inv (a : MatchesCharts f l s N M) : MatchesCharts f.symm s l M N where
 inputs := forall₂_flip (fun _ _ g => g.inv) a.inputs
 output_eq := a.output_eq.symm
 agreesAtInfinity:=a.agreesAtInfinity.mono fun x h=> by change f.symm _=_;rw [←h]; simp
 locallyInvertible:=by intro x;obtain ⟨_,rfl⟩:=f.surjective x; exact fun i=>(a.locallyInvertible _ ((a.avoidsVertices _).mp i)).inverse

lemma mul (a : MatchesCharts f l s N Q') (b : MatchesCharts g s r Q' M) :
    MatchesCharts (f*g) l r N M where
 inputs := forall₂_mono (f := ConeChart.Matches f) (g := ConeChart.Matches g) (fun _ _ _ u v => ConeChart.Matches.trans (f := f) (g := g) u v) a.inputs b.inputs
 output_eq := a.output_eq.trans b.output_eq

 agreesAtInfinity := (b.agreesAtInfinity.eventually.and a.agreesAtInfinity.eventually).mono fun x h => by
   change f ((g∘M.chart) x) = _
   rw [h.1]; exact h.2
 locallyInvertible x i := (a.locallyInvertible _ ((b.avoidsVertices _).mpr i)).comp (b.locallyInvertible _ i)

lemma one(l N) : MatchesCharts 1 l l N N where
 inputs := forall₂_refl _ fun _ _ => ConeChart.Matches.refl _
 output_eq := rfl
 agreesAtInfinity := EventuallyEq.rfl
 locallyInvertible _ _ := LocallyInvertible.id

end MatchesCharts

structure ConeEquivalence (f : AmbientHomeomorph) (l r : List ConeChart) (N M : ConeChart)
    (W Z : FramedSurface) :
    Prop extends MatchesCharts f l r N M where
 pull (x : SpaceTime) : PullsBackAt W Z f x

lemma ConeEquivalence.eq(h : ConeEquivalence f l r N M W Z) (a : W.ZeroOffSupport)
    (b : Z.ZeroOffSupport) :
    W.pullback f = Z :=
  FramedSurface.eq_of_agreeAt fun _ => (h.pull _).agrees_pullback a b

lemma ConeEquivalence.inv(h : ConeEquivalence f l r N M W Z) : ConeEquivalence f.symm r l M N Z W :=
  ⟨h.toMatchesCharts.inv, by intro x;obtain ⟨_, rfl⟩ := f.surjective x;exact (h.pull _).inv⟩

lemma ConeEquivalence.mul(a : ConeEquivalence f l s N Q' W Y) (b : ConeEquivalence g s r Q' M Y Z) :
    ConeEquivalence (f*g) l r N M W Z := ⟨a.toMatchesCharts.mul b.toMatchesCharts,
        fun _ => (a.pull _).comp (b.pull _)⟩

lemma ConeEquivalence.one(l M W) : ConeEquivalence 1 l l M M W W :=
  ⟨MatchesCharts.one .., PullsBackAt.refl _⟩

structure ConicalSurface (l : List ConeChart) (N : ConeChart) (W : FramedSurface) : Prop where
   distinct_vertices : l.Pairwise (fun x y => x.vertex ≠ y.vertex)
   zeroOffSupport : W.ZeroOffSupport
   regularOffVertices(x : SpaceTime)(h : AvoidsVertices l x) : FramedLocus.RegularAt (fun _ : ℝ => framedLocus W) 0 x
   inputCones (i)(h : i ∈ l) : ∀ᶠ x in 𝓝 (0 : SpaceTime), PullsBackAt W (i.link.Cone 0) i.chart x
   outputCone : ∀ᶠ x in cocompact SpaceTime, PullsBackAt W (N.link.Cone 0) N.chart x

lemma ConicalSurface.avoidsVertices (a : ConicalSurface l N W) :
    ∀x ∈ W.support, AvoidsVertices l x := by
  rintro _ b i h rfl
  exact (lt_irrefl (0 : ℝ)) (GenericLink.shell ((a.inputCones _ h).self_of_nhds.mem.mp b)).1

lemma MatchesCharts.coneEquivalence (h : MatchesCharts f l r N M) (a : ConicalSurface l N W) :
   ConeEquivalence f l r N M W (W.pullback f) :=
 ⟨h, fun _ => ⟨Iff.rfl, fun e => h.locallyInvertible _ ((h.avoidsVertices _).mp
         (a.avoidsVertices _ e)), fun _ => rfl⟩⟩

lemma eventually_nhds_cocompact {X} [TopologicalSpace X] [T2Space X] {P : X→Prop}
    (a : ∀ᶠ x in cocompact X, P x) :
     ∀ᶠ x in cocompact X, ∀ᶠ y in 𝓝 x, P y := by
  obtain ⟨S, i, j⟩ := mem_cocompact.mp a
  exact Eventually.mono (i.compl_mem_cocompact : ∀ᶠ x in cocompact X, x ∉
      S) fun _ y => (i.isClosed.isOpen_compl.eventually_mem y).mono fun _ k => j k

lemma tendsto_smul_zero (r : ℝ) : Tendsto (r • ·) (𝓝 (0 : SpaceTime)) (𝓝 0) := by
  simpa [ContinuousAt] using! (continuousAt_const.smul (continuousAt_id (x := (0 : SpaceTime)))
      (f := fun _ => r))

lemma PullsBackAt.out {x} (v : ConeEquivalence f l r N M W Z) {g : SpaceTime→SpaceTime}
 (a : PullsBackAt W Y (f∘g) x) : PullsBackAt Z Y g x := by
  rw [show g = f.symm ∘ (f∘g) from funext fun _ => by simp]
  exact (v.inv.pull _).comp a

lemma MatchesCharts.conicalSurface(h : MatchesCharts f l r N M) (a : ConicalSurface l N W) :
   ConicalSurface r M (W.pullback f) := by
 let v := h.coneEquivalence a
 refine ⟨?_, a.zeroOffSupport.etch _, ?_, ?_, ?_⟩
 · have i : (r.map (f ∘ ConeChart.vertex)).Pairwise (·≠·) := by
      rw [←map_eq_of_forall₂ h.inputs ConeChart.vertex (f ∘ ConeChart.vertex)
          (fun _ _ m => m.base.symm)]
      exact List.pairwise_map.mpr a.distinct_vertices
   exact (List.pairwise_map.mp i).imp (fun k y => k (congrArg f y))

 · intro x i
   exact FramedLocus.RegularAt.pullback (r := fun _ => 0) (l := fun _ => f)
      (Eventually.of_forall fun _ => contDiffAt_const)
      ((continuousAt_snd.eventually (h.locallyInvertible _ i).smoothNear).mono fun _ y => y.comp _ contDiffAt_snd)
      (a.regularOffVertices _ ((h.avoidsVertices x).mpr i)) (h.locallyInvertible _ i).surjective_deriv
 · intro i p
   obtain ⟨j, e, k, t, u, w⟩ := forall₂_exists_left h.inputs i p
   filter_upwards [(tendsto_smul_zero t).eventually (a.inputCones j e), w.eventually_nhds] with x b
     n
   rw[←k]
   exact PullsBackAt.out v
      ((b.comp (PullsBackAt.dilation _ u x)).resp n)
 filter_upwards [a.outputCone, eventually_nhds_cocompact h.agreesAtInfinity] with x b n
 rw[←h.output_eq]
 exact PullsBackAt.out v (b.resp n)

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

def LocatedLink.translatedChart (s : LocatedLink) : ConeChart where
 link := s.1
 chart := translation (GenericLink.vertex s.2)
 locallyInvertible _ _ := (translation_smoothInvertible _).locallyInvertible _

lemma LocatedLink.translatedChart_vertex(s : LocatedLink) :
    s.translatedChart.vertex = GenericLink.vertex s.2 := zero_add _

def standardChart (m : GenericLink) : ConeChart := ⟨m, 1, fun _ _ => LocallyInvertible.id⟩

lemma translatedChart_matches (f : SpaceTime→SpaceTime) (x y : LocatedLink) :
    ConeChart.Matches f x.translatedChart y.translatedChart ↔ matchesLocatedLink f x y := by
  constructor
  · rintro ⟨h, k, p, u⟩
    refine ⟨h, k, p, ?_⟩
    have v : Tendsto (·-GenericLink.vertex y.2) (𝓝 (GenericLink.vertex y.2)) (𝓝 0) := by
       simpa [ContinuousAt] using! (continuousAt_id (x := GenericLink.vertex y.2) |>.sub
           continuousAt_const (g := fun _ => GenericLink.vertex y.2))
    filter_upwards [v.eventually u] with x q
    change f (x-GenericLink.vertex y.2+ GenericLink.vertex y.2) = _ at q
    rw [sub_add_cancel] at q;exact q
  rintro ⟨h, k, p, u⟩
  refine ⟨h, k, p, ?_⟩
  rw [←LocatedLink.translatedChart_vertex] at u
  filter_upwards [y.translatedChart.chart.continuous.continuousAt.eventually u.eventually] with z e
  rw [e]; simp [GenericLink.zoom, LocatedLink.translatedChart, translation]

variable {l r : List LocatedLink} {m N : GenericLink} {W Z : FramedSurface} {f : AmbientHomeomorph}
  {i j : ClosedMap}

lemma matches_translatedCharts (d : SmoothInvertible.CompactlySupported f)
    (h : List.Forall₂ (matchesLocatedLink f) l r) (N : GenericLink) :
  MatchesCharts f (l.map LocatedLink.translatedChart) (r.map LocatedLink.translatedChart)
    (standardChart N) (standardChart N) where

   inputs := by
     induction h with
     | nil=>exact .nil
     | cons a _ ih=>exact .cons ((translatedChart_matches ..).mpr a) ih
   output_eq := rfl
   agreesAtInfinity := d.large
   locallyInvertible _ _ := d.locallyInvertible _

lemma matches_dilations (k : MatchesCharts f (l.map LocatedLink.translatedChart)
      (r.map LocatedLink.translatedChart) (standardChart N) (standardChart N)) :
    SmoothInvertible.CompactlySupported f ∧ List.Forall₂ (matchesLocatedLink f) l r := by
 have h : f =ᶠ[cocompact SpaceTime] id := k.agreesAtInfinity
 have t : List.Forall₂ (matchesLocatedLink f) l r := by
   simpa only [List.forall₂_map_left_iff, List.forall₂_map_right_iff,
       translatedChart_matches] using k.inputs
 refine ⟨⟨LocallyInvertible.smoothInvertible ?_, h⟩, t⟩
 intro x; by_cases a : AvoidsVertices (r.map LocatedLink.translatedChart) x
 · exact k.locallyInvertible _ a
 simp only [AvoidsVertices, not_forall, List.mem_map] at a
 obtain ⟨_, ⟨s, b, rfl⟩, q⟩ := a
 obtain ⟨u, _, c, d, y, g⟩ := forall₂_exists_left t s b
 have e : x = GenericLink.vertex s.2 := (not_not.mp q).trans (s.translatedChart_vertex)
 rw [e]
 refine LocallyInvertible.congr ?_ g
 convert (dilation.f y.ne' (-d • GenericLink.vertex s.2 + GenericLink.vertex u.2)).locallyInvertible _ using 1
 funext i;simp [GenericLink.zoom, dilation, sub_eq_add_neg, smul_add, add_assoc]

private lemma translatedCone_pullback(x : LocatedLink) (z) :
    PullsBackAt x.cone (x.1.Cone 0) x.translatedChart.chart z := by
  simpa [show (x.translatedChart.chart : SpaceTime→SpaceTime) =
      GenericLink.zoom 0 x.2 1 from funext
      fun z => by simp [LocatedLink.translatedChart, translation, GenericLink.zoom, show GenericLink.vertex 0 = 0 from rfl]]
    using! (show PullsBackAt x.cone _ _ z from PullsBackAt.zoom x.1 0 x.2 one_pos z)

lemma OrderedCones.conicalSurface (w : OrderedCones l N W) :
    ConicalSurface (l.map LocatedLink.translatedChart) (standardChart N) W := by
 refine ⟨?_, w.zeroOffSupport, ?_, ?_, w.agreesAtInfinity.mono fun _ y => PullsBackAt.make' y⟩
 · refine List.pairwise_map.mpr (w.ordered.imp (fun {x y} e h => ?_) )
   rw [LocatedLink.translatedChart_vertex, LocatedLink.translatedChart_vertex] at h
   exact (show x.2.1 < y.2.1 from e).ne (congrArg (fun a : SpaceTime => a.2.1) h)
 · exact fun _ h => w.regularOffVertices _ fun i p e => h _ (List.mem_map.mpr ⟨i, p, rfl⟩)
     (e.trans (i.translatedChart_vertex).symm)
 intro _ i
 obtain ⟨u, y, rfl⟩ := List.mem_map.mp i
 have g := w.agreesNearVertex _ y
 rw[←u.translatedChart_vertex] at g
 exact ((u.translatedChart.chart.continuous.continuousAt (x := 0)).eventually g).mono fun t
   k => (PullsBackAt.make' k).comp (translatedCone_pullback u t)

lemma ConicalSurface.orderedCones (w : ConicalSurface (l.map LocatedLink.translatedChart)
      (standardChart N) W) (t : l.Pairwise LocatedLink.before) :
    OrderedCones l N W := by
 refine ⟨t, w.zeroOffSupport, ?_, ?_, ?_⟩
 · intro x h;apply w.regularOffVertices
   intro _ k;obtain ⟨u, y, rfl⟩ := List.mem_map.mp k
   rw[LocatedLink.translatedChart_vertex];exact h _ y
 · intro x u
   rw[←x.translatedChart_vertex, ConeChart.vertex, ←x.translatedChart.chart.map_nhds_eq,
       eventually_map]
   filter_upwards [w.inputCones _ (List.mem_map.mpr ⟨_, u, rfl⟩)] with z y
   have g : PullsBackAt W x.cone id (x.translatedChart.chart z) :=
      (show PullsBackAt W x.cone (x.translatedChart.chart∘x.translatedChart.chart.symm) _ from
        (by rw[x.translatedChart.chart.symm_apply_apply];exact y : PullsBackAt W _ (x.translatedChart.chart : SpaceTime→SpaceTime) (x.translatedChart.chart.symm (x.translatedChart.chart z))).comp
        (translatedCone_pullback _ _).inv).resp (Eventually.of_forall fun _ => (x.translatedChart.chart.apply_symm_apply _).symm)
   exact (show W.pullback id = W from W.pullback_id) ▸ g.agrees_pullback w.zeroOffSupport
     (GenericLink.zeroOffSupport_cone _ _)
 exact w.outputCone.mono fun x y => by
   have u : (W.pullback id).AgreeAt _ _ :=
     y.agrees_pullback w.zeroOffSupport (GenericLink.zeroOffSupport_cone _ _)
   rwa [show W.pullback id = W from W.pullback_id] at u

variable {q : List ConeChart} {B : ConeChart}

def SurfaceMap (l : List ConeChart) (N : ConeChart) (W : FramedSurface) (p : ClosedMap) : Prop :=
  ∃r : List LocatedLink, ∃Z, ∃f : AmbientHomeomorph,
    PositiveOrderedCones r N.link Z ∧ ConeEquivalence f l (r.map LocatedLink.translatedChart) N
      (standardChart N.link) W Z ∧ LimitingMovieMap Z p

lemma SurfaceMap.transport (a : SurfaceMap q B W i) {g : AmbientHomeomorph} {r : List ConeChart}
    {D : ConeChart}
 (h : ConeEquivalence g q r B D W Z) : SurfaceMap r D Z i := by
 obtain ⟨r', Y, f, z, v, p⟩ := a
 have e := h.inv.mul v
 rw[h.output_eq] at z e
 exact ⟨_, _, _, z, e, p⟩

lemma SurfaceMap.unique (a : SurfaceMap q B W i) (b : SurfaceMap q B W j) : i.Homotopic j := by
  obtain ⟨_, _, _, m, n, p⟩ := a;obtain ⟨_, _, _, y, v, u⟩ := b
  have d := n.inv.mul v
  obtain ⟨k, w⟩ := matches_dilations d.toMatchesCharts
  have e := d.eq m.zeroOffSupport y.zeroOffSupport
  subst e
  exact (m.limitingMap_pullback y k w p).unique u

lemma SurfaceMap.ends (a : SurfaceMap q B W i) :
   i.source = concatenatedWord (q.map ConeChart.link) ∧ i.target = closedWord B.link.curve := by
   obtain ⟨s, _, _, m, n, p⟩ := a
   have u : q.map ConeChart.link = s.map Prod.fst :=
     (map_eq_of_forall₂ n.inputs ConeChart.link ConeChart.link fun _ _ h => h.1).trans
        (by rw[List.map_map];rfl)
   rw [u]
   exact m.ends p

lemma SurfaceMap.exists_map (w : ConicalSurface q B W)
    (k : MatchesCharts f q (l.map LocatedLink.translatedChart) B (standardChart B.link))
  (t : l.Pairwise LocatedLink.before) :
   ∃i, SurfaceMap q B W i := by
   let z := (k.conicalSurface w).orderedCones t
   obtain ⟨g, v, y, u⟩ := z.exists_positiveOrderedCones
   let gs : AmbientHomeomorph := v.homeomorph

   have j := matches_translatedCharts (f := gs) v (forall₂_refl (l := l) _ y) (B.link)
   have d := (k.coneEquivalence w).mul (j.coneEquivalence (k.conicalSurface w))
   obtain ⟨_, p⟩ := u.exists_limitingMap
   exact ⟨_, _, _, _, u, d, p⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open PushOff

lemma framingNumber_dilation (L : FramedCurve) (u : RegularFramedLink L) (v : Space) {s : ℝ}
    (h : 0 < s) :
    RegularFramedLink (L.pullback (dilation s v)) ∧ L.framingNumber =
      (L.pullback (dilation s v)).framingNumber := by
 let r := fun x => 1-Real.smoothTransition x+Real.smoothTransition x*s
 have p(x) : 0 < r x := by
   have a := Real.smoothTransition.nonneg x; have b := Real.smoothTransition.le_one x
   unfold r
   cases a.eq_or_lt with
   | inl i=>rw[←i];simp
   | inr i=>linear_combination mul_pos i h + b
 let g := fun x => dilation (r x) (x•v)
 have d : DiffeomorphismFamily g := ⟨fun x => dilation.f (p x).ne' _,
   by unfold g dilation r Function.uncurry;have :=Real.smoothTransition.contDiff (n:=⊤);fun_prop⟩

 have e : RegularFramedLink (L.pullback (dilation s v)) :=
   ⟨regular_pullback u.1 (dilation.f h.ne' _), u.2.etch _⟩
 refine ⟨e, ?_⟩

 have j :=
   framingNumber_invariant (fun _ _ => regular_pullbackMovie u.1 d _) zero_lt_one
     (zeroOffSupport_pullback _ u.2 _)
 simp only [slice_pullbackMovie _ d.smooth, Function.uncurry, g, r, Real.smoothTransition.zero,
     Real.smoothTransition.one, sub_self, zero_smul, one_smul, one_mul, zero_add, zero_mul,
     sub_zero, add_zero] at j
 rw [show L.pullback (fun v => dilation 1 0 v) = L by
      rw[show (fun v => dilation 1 (0 : Space) v) = id from by ext <;> simp [dilation]]
      exact FramedCurve.zeroOffSupport_id u.2 Function.injective_id (fun _ _ => EventuallyEq.rfl)] at j
 exact j u e

lemma Cone.framingNumber_slice (M : GenericLink) (z : Space) {t : ℝ} (h : 0 < t) :
 RegularFramedLink ((M.Cone z).slice t) ∧ M.curve.framingNumber =
   ((M.Cone z).slice t).framingNumber := by
 have p : SmoothNear (Function.uncurry (fun _ : ℝ => fun t : ℝ => t⁻¹)) (0, t) :=
   (continuousAt_snd.eventually (lt_mem_nhds h)).mono fun _ e => contDiffAt_snd.inv (ne_of_gt e)
 rw [(GenericLink.agrees_with_movingLink h).ends, movingLink, slice_spatialDilation
     (s := fun _ => fun t => (id t)⁻¹) (f := fun _ x => -(id x)⁻¹ • z) p
     (p.mono fun _ e => e.neg.smul contDiffAt_const), slice_constantMovie]
 exact framingNumber_dilation M.curve ⟨M.regular, M.zeroOffSupport⟩ _ (inv_pos.mpr h)

def totalFraming (l : List GenericLink) := (l.map fun x => x.curve.framingNumber).sum

lemma CurveUnion.framingNumber_union {L M : FramedCurve} {a : ℝ}
 (s : RegularFramedLink L) (t : RegularFramedLink M)
 (u : ∀x ∈ L.support, x.1 < a)(v : ∀x ∈ M.support, a < x.1) :
 RegularFramedLink (curveUnion L M) ∧ (curveUnion L M).framingNumber =
   L.framingNumber+M.framingNumber := by
 have h : DisjointRegularLinks L M :=
   ⟨s.2, t.2, s.1, t.1, disjoint_left.mpr fun x p q => lt_asymm (u _ p) (v _ q)⟩
 have g : RegularFramedLink (curveUnion L M) := ⟨h.reg, fun x p => by
   change L.conormal x+M.conormal x = 0
   simp [s.2 _ fun i => p (Or.inl i), t.2 _ fun i => p (Or.inr i)]⟩

 refine ⟨g, framingNumber_horizontalSplit (a := a) ⟨?_, u, v, ?_, ?_⟩ s t g⟩
 · rintro x (i|i)
   exact (u x i).ne
   exact (v x i).ne'
 · intro b e
   have g (z) : z ∉ M.fiber b := fun m => e.not_gt (v (b, z) m)
   exact ⟨Set.ext fun z => (or_iff_left (g _)).symm, fun z _ => show _ =
       L.conormal _+M.conormal _ from by rw [t.2 _ (g _), add_zero]⟩
 intro b e
 have g (z) : z ∉ L.fiber b := fun m => e.not_gt (u (b, z) m)
 exact ⟨Set.ext fun z => (or_iff_right (g _)).symm, fun z _ => show _ =
     L.conormal _+M.conormal _ from by rw [s.2 _ (g _), zero_add]⟩

lemma LocatedLink.framingNumber_sum(l : List LocatedLink) (h : l.Pairwise LocatedLink.before) :
 ∀ᶠ t in 𝓝[>] (0 : ℝ),
    RegularFramedLink ((cones l).slice t) ∧ ((cones l).slice t).framingNumber =
      totalFraming (l.map Prod.fst) := by
 induction l with
 | nil=>
    apply Eventually.of_forall;intro t
    rw [show cones [] = 0 from rfl]
    have g : RegularFramedLink ((0 : FramedSurface).slice t) :=
      ⟨⟨isCompact_empty, fun _ => ⟨fun _ => Eventually.of_forall fun _ => notMem_empty _,
     fun m => (notMem_empty _ m).elim, fun m => (notMem_empty _ m).elim⟩⟩, fun _ _ => rfl⟩
    have p :=
      (CurveUnion.framingNumber_union (a := 0) g g (fun _ m => (notMem_empty _ m).elim)
          (fun _ m => (notMem_empty _ m).elim)).2
    rw [← slice_union, show FramedSurface.join 0 0 = 0 from add_zero _] at p
    exact ⟨g, show _ = 0 from by omega⟩
 | cons i l ih=>
    obtain ⟨x, v, d⟩ := LocatedLink.exists_separator (List.pairwise_cons.mp h).1
    have y := (localizes_near_centers (l := [i]) (U := Iio x)
       (fun _ t=>by simp at t; exact t.symm ▸ gt_mem_nhds v)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
    have z := (localizes_near_centers (l := l) (U := Ioi x)
       (fun _ t => lt_mem_nhds (d _ t))).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))

    filter_upwards [y, z, ih (List.pairwise_cons.mp h).2, self_mem_nhdsWithin] with t s u n p
    rw [show cones [i] = i.cone by simp [cones]] at s
    have f := Cone.framingNumber_slice i.1 i.2 (show 0 < t from p)
    have q := CurveUnion.framingNumber_union f.1 n.1 s u
    rw [←slice_union] at q
    rw [show cones (i::l) = i.cone.join (cones l) from List.sum_cons]
    refine ⟨q.1, q.2.trans ?_⟩
    rw[← f.2, n.2];simp [totalFraming]

theorem SurfaceMap.framing_sum {l : List ConeChart} {N : ConeChart} {W : FramedSurface}
    {p : ClosedMap}
   (k : SurfaceMap l N W p) :
   totalFraming (l.map ConeChart.link) = N.link.curve.framingNumber := by
 obtain ⟨_, Z, _, c, n, y⟩ := k
 obtain ⟨_, C, rfl, h, j⟩ := c.exists_orderedFamily
 have u : l.map ConeChart.link = C.locatedLinks.map Prod.fst :=
   (map_eq_of_forall₂ n.inputs ConeChart.link ConeChart.link fun _ _ h => h.1).trans
        (by rw[List.map_map];rfl)
 obtain ⟨a, e, f, b, r⟩ := (y.and (j.agrees_near_zero.filter_mono nhdsWithin_le_nhds |>.and
     ((LocatedLink.framingNumber_sum C.locatedLinks (List.pairwise_ofFn.mpr h)).and self_mem_nhdsWithin))).exists
 rw[(C.cones_locatedLinks).1, ←f.ends] at b
 obtain ⟨x, g, t, d⟩ :=
   (e.and (j.toConicalMovie.conicalIsotopy.agrees_atTop.and (eventually_gt_atTop 0))).exists
 have p := g.admissible.sits (t := 0)
 have v := Cone.framingNumber_slice N.link 0 d
 rw[←(t 0).ends] at v
 exact (congrArg totalFraming u).trans <|
    b.2.symm.trans <| (framingNumber_invariant p.regularSlab p.span c.zeroOffSupport b.1 v.1).trans v.2.symm

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LocalHomeomorphisms
variable {f : SpaceTime→SpaceTime}

def multiplePreimages(f:SpaceTime→SpaceTime):Set SpaceTime:={y|∃x z,x≠z∧ f x=y∧f z=y}

lemma isOpen_multiplePreimages (m : IsOpenMap f) : IsOpen (multiplePreimages f) := by
 apply isOpen_iff_forall_mem_open.mpr
 rintro _ ⟨x, z, n, rfl, e⟩
 obtain ⟨U, V, u, v, a, b, d⟩ := t2_separation n
 refine ⟨f '' U ∩ f '' V, ?_, (m _ u).inter (m _ v), ⟨x, a, rfl⟩, ⟨z, b, e⟩⟩
 rintro _ ⟨⟨_, i, rfl⟩, _, j, p⟩
 exact ⟨_, _, d.ne_of_mem i j, rfl, p⟩

abbrev LocallyHomeomorphic(f : SpaceTime→SpaceTime) (x : SpaceTime) :=
  ∃k : OpenPartialHomeomorph SpaceTime SpaceTime, x ∈ k.source ∧ f=ᶠ[𝓝 x]k

lemma LocallyHomeomorphic.make {x} (n : LocallyInvertible f x) : LocallyHomeomorphic f x :=
  ⟨_, n.mem_source, EventuallyEq.rfl⟩

lemma LocallyHomeomorphic.ambientHomeomorph {x} {g : AmbientHomeomorph} (e : f=ᶠ[𝓝 x]g) :
    LocallyHomeomorphic f x :=
 ⟨g.toOpenPartialHomeomorph, mem_univ _, e⟩

lemma global_homeomorph {g : AmbientHomeomorph} (n : ∀x, LocallyHomeomorphic f x)
   (e : f=ᶠ[cocompact SpaceTime]g) : ∃d : AmbientHomeomorph, f = d := by
 have h : IsLocalHomeomorph f := IsLocalHomeomorph.mk _ (by
   intro x
   obtain ⟨k, y, r⟩ := n x
   exact ⟨k.restr _,⟨y,mem_interior_iff_mem_nhds.mpr r⟩,fun z u=>interior_subset (s:={z|f z=k z}) u.2⟩ )

 have u : IsProperMap f := isProperMap_iff_tendsto_cocompact.mpr
   ⟨h.continuous, Tendsto.congr' e.symm g.map_cocompact.le⟩

 have w : IsClosedMap f := u.isClosedMap
 have s : Function.Surjective f := Set.range_eq_univ.mp ((show IsClopen (range f) from
    ⟨w.isClosed_range, h.isOpenMap.isOpen_range⟩).eq_univ (range_nonempty f))
 have t : IsOpen (multiplePreimages f)ᶜ := by
    apply isOpen_iff_forall_mem_open.mpr
    intro p a
    obtain ⟨x, rfl⟩ := s p
    obtain ⟨U, i, xu, b⟩ := h.isLocallyInjective x
    refine ⟨(f '' Uᶜ)ᶜ, ?_, (w _ i.isClosed_compl).isOpen_compl, ?_⟩
    · rintro y yv ⟨z, q, l, rfl, g⟩
      exact l (b (by_contra fun j => yv ⟨z, j, rfl⟩)
                    (by_contra fun j => yv ⟨q, j, g⟩) g.symm)
    rintro ⟨_, k, e⟩
    exact a ⟨x, _, ne_of_mem_of_not_mem xu k, rfl, e⟩
 obtain ⟨K, i, p⟩ := mem_cocompact.mp e
 have all : (multiplePreimages f)ᶜ = univ :=
    (show IsClopen (multiplePreimages f)ᶜ from ⟨(isOpen_multiplePreimages h.isOpenMap).isClosed_compl, t⟩).eq_univ (by
       obtain ⟨y, z⟩ :=
         Eventually.exists ((i.image h.continuous).compl_mem_cocompact :
             ∀ᶠ y in cocompact SpaceTime, y ∉ f '' K)
       use y
       rintro ⟨x, x', j, rfl, e⟩
       exact j (g.injective ((p (show x∉K from fun u=>z ⟨_,u,rfl⟩)).symm.trans <|
                     e.symm.trans <|
                     p (show x' ∉ K from fun u => z ⟨_, u, e⟩))))

 refine ⟨h.toHomeomorphOfBijective ⟨?_, s⟩, rfl⟩
 intro x z b
 exact by_contra fun e => (Set.ext_iff.mp all (f z)).mpr trivial ⟨_, _, e, b, rfl⟩

/-- Patch by an open cover. -/
lemma glueOn {S T : Set SpaceTime} (u : IsOpen S) (v : IsOpen T) (k : IsCompact Tᶜ)
    (cover : S∪T = univ)
    {f g : AmbientHomeomorph}(e : Set.EqOn f g (S∩T)) : ∃p : AmbientHomeomorph, EqOn p f S ∧
      EqOn p g T := by
 let h : SpaceTime→SpaceTime := S.piecewise f g
 have i : EqOn h f S := fun _ a => piecewise_eq_of_mem S _ _ a
 have j : EqOn h g T := fun x b => by
     by_cases a : x ∈ S
     · exact (i a).trans (e ⟨a, b⟩)
     exact piecewise_eq_of_notMem S _ _ a
 obtain ⟨p, w⟩ := global_homeomorph (f := h)
    (fun x => by
       rcases ((Set.ext_iff.mp cover x).mpr (mem_univ _)) with m|m
       · exact LocallyHomeomorphic.ambientHomeomorph ((u.eventually_mem m).mono fun _ a => i a)
       exact LocallyHomeomorphic.ambientHomeomorph ((v.eventually_mem m).mono fun _ a => j a))
       (Eventually.mono k.compl_mem_cocompact fun _ a => j ((not_not.mp a)))
 rw [w] at i j
 exact ⟨_, i, j⟩

lemma glue_at_level {c : SpaceTime→ℝ} (w : Continuous c) (k : Tendsto c (cocompact SpaceTime) atTop)
    {a b : ℝ} (e : a < b)
     {f g : AmbientHomeomorph}
     (near : ∀x, a < c x→c x < b→f x = g x) :
  ∃p : AmbientHomeomorph, (∀x, c x < b→(p : SpaceTime→SpaceTime)=ᶠ[𝓝 x] f) ∧
    (∀x, a < c x→(p : SpaceTime→SpaceTime)=ᶠ[𝓝 x] g) := by
 let U:={x|c x<b};let V:={x|a<c x}

 have u : IsOpen U := isOpen_lt w continuous_const
 have v : IsOpen V := isOpen_lt continuous_const w
 obtain ⟨K, i, j⟩ := mem_cocompact.mp (k.eventually (eventually_gt_atTop a))
 obtain ⟨p, r, s⟩ := glueOn u v (i.of_isClosed_subset v.isClosed_compl
    (compl_subset_comm.mp j)) (f := f) (g := g)
    (by ext x;exact iff_of_true (show c x < b ∨ a < c x by grind) (mem_univ _))
    (fun _ m => near _ m.2 m.1)
 exact ⟨_, fun _ h => (u.eventually_mem h).mono fun _ a => r a,
     fun _ h => (v.eventually_mem h).mono fun _ a => s a⟩

end LocalHomeomorphisms

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

abbrev RealEuclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

def euclideanEquiv : SpaceTime ≃L[ℝ] RealEuclidean 4 := LinearEquiv.toContinuousLinearEquiv {
  toFun := fun x => WithLp.toLp _ ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  invFun := fun v => (v 0, v 1, v 2, v 3)
  left_inv := by intro; simp
  right_inv := by intro; ext i;fin_cases i <;> simp
  map_add' := by intros;ext i;fin_cases i <;> simp
  map_smul' := by intros;ext i;fin_cases i <;> simp }

def euclideanRadius(x : SpaceTime) := ‖euclideanEquiv x‖

namespace euclideanRadius

lemma continuous : Continuous euclideanRadius := euclideanEquiv.continuous.norm

lemma smooth {x : SpaceTime} (u : x ≠ 0) : SmoothNear euclideanRadius x :=
   (isOpen_ne.eventually_mem u).mono fun _ y => euclideanEquiv.contDiff.contDiffAt.norm ℝ
      (fun h => y (euclideanEquiv.injective (by rw[map_zero, h])))

@[simp]
lemma zero : euclideanRadius 0 = 0 := by simp [euclideanRadius]

lemma smul (k:ℝ)(x:SpaceTime): euclideanRadius (k • x)=|k| * euclideanRadius x:=by simp [euclideanRadius,norm_smul]

lemma smul_of_nonneg {k} (p : 0 ≤ k) (x : SpaceTime) :
    euclideanRadius (k • x) = k*euclideanRadius x := by
  rw [smul, abs_of_nonneg p]

lemma nonneg(x : SpaceTime) : 0 ≤ euclideanRadius x := norm_nonneg _

lemma pos{x : SpaceTime} (u : x ≠ 0) : 0 < euclideanRadius x :=
  norm_pos_iff.mpr fun h => u (euclideanEquiv.injective (by rw[map_zero, h]))

def closedBall(r:ℝ):Set SpaceTime:={x|euclideanRadius x≤r}

lemma convex(r : ℝ) : Convex ℝ (closedBall r) := by
  rw [show closedBall r = euclideanEquiv.toLinearEquiv.toLinearMap ⁻¹' Metric.closedBall 0 r by
     ext; simp [closedBall, euclideanRadius]]
  exact (convex_closedBall _ _).linear_preimage _

lemma tendsto_atTop : Tendsto euclideanRadius (cocompact SpaceTime) atTop :=
  tendsto_norm_cocompact_atTop.comp euclideanEquiv.toHomeomorph.map_cocompact.le

lemma compact_closedBall(r : ℝ) : IsCompact (closedBall r) := by
  obtain ⟨K, i, j⟩ := mem_cocompact.mp (tendsto_atTop.eventually (eventually_gt_atTop r))
  exact i.of_isClosed_subset (isClosed_le continuous continuous_const)
    (fun x y => by_contra (fun t => (not_lt.mpr (show euclideanRadius x ≤ r from y)) (j t)))

lemma locally_in {A : Set SpaceTime} (p : A∈𝓝 0) : ∀ᶠ t in 𝓝 (0 : ℝ), closedBall t ⊆ A := by
  obtain ⟨d, u, m⟩ := Metric.mem_nhds_iff.mp (euclideanEquiv.symm.continuous.continuousAt
     (show _∈𝓝 (euclideanEquiv.symm 0) by simpa using p))
  filter_upwards [Iio_mem_nhds u] with t z x b
  exact euclideanEquiv.symm_apply_apply x ▸ m
    (by simpa [euclideanRadius] using (b : euclideanRadius x ≤ t).trans_lt z : euclideanEquiv x ∈ _)

lemma fderiv_apply_self {x : SpaceTime} (m : x ≠ 0) :
    fderiv ℝ euclideanRadius x x = euclideanRadius x := by
 let g : ℝ→SpaceTime := fun t => t • x
 have s: HasDerivAt g x 1:=by simpa using ((hasDerivAt_id' (1:ℝ)).smul_const x)
 have o : g 1 = x := one_smul _ _
 have h := ((show DifferentiableAt ℝ euclideanRadius (g 1) by rw[o];exact (smooth m).self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 1 s)
 rw [o] at h
 exact (h.congr_of_eventuallyEq (f₁ := fun t => t * euclideanRadius x)
    (by filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with t y;exact (smul_of_nonneg y.le _).symm)).unique
       (by simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (euclideanRadius x))

end euclideanRadius

end

end OAI.Geometry.Skein.Projection
