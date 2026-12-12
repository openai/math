import OAI.Geometry.Skein.SpatialAlgebra.Unary
import OAI.Geometry.Skein.WeightedTangle.PortAction.ChartSubstitution

/-!
Reflection carries tube charts and their associated layouts to charts for the opposite operation.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category
open SpatialAlgebra (Operation ObjectFamily Color allSignatures)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open PortCharts (All)

variable {J : Type} {B : I → BareSiteFamily P} {c : BareSiteFamily P} {D : J → BareSiteFamily P}
  {x : I → PortShape} {s : PortShape} {y : J → PortShape}

open SpatialAlgebra (Unary)

variable {c' : BareSiteFamily P} {B' : I → BareSiteFamily P}

abbrev ReflectionMap (c c' : BareSiteFamily P) := SpatialAlgebra.Unary c.minus c'

def reflectionPlacement (g : ReflectionMap c c') (p : P) : Interior c → Interior c' :=
  (Unary.embedding g p).f

def mapTangle (g : ReflectionMap c c') (p) (a : BareTangle c p) : BareTangle c' p :=
  (g.op p).insert (fun _ => a.opposite)

lemma reflectionPlacement_inj (g : ReflectionMap c c') (p) : Injective (reflectionPlacement g p) :=
  (Unary.embedding g p).inj

lemma reflectionPlacement_here (g : ReflectionMap c c') (p x) :
    LocalDiffeoAt (Inner c.chamber) (Inner c'.chamber) (reflectionPlacement g p) x :=
  place_here (Unary.embedding g p) x

lemma reflectionPlacement_plot (g : ReflectionMap c c') (p x) :
    PlotAt (Inner c.chamber) (Inner c'.chamber) (reflectionPlacement g) p x :=
  (g.pp.slot ()).piecewiseSmoothAt p x

lemma reflectionPlacement_back (g : ReflectionMap c c') (p a) :
    pullFrame (Inner c.chamber) (B := Inner c'.chamber) (reflectionPlacement g p)
      (frame (mapTangle g p a)) = frame a :=
  congrArg Field.frame ((g.op p).pull_insert (fun _ => a.opposite) ())

def mapFamily (g : ReflectionMap c c') (a : ObjectFamily c) : ObjectFamily c' :=
  Unary.apply g ⟨fun p => (a.get p).opposite, a.pp.opposite⟩

structure SurjectiveReflection (g : ReflectionMap c c') : Prop where
  reflectionPlacement (p) : Surjective (reflectionPlacement g p)
  mapTangle (p) : Surjective (mapTangle g p)

lemma surjectiveReflection_of (g : ReflectionMap c c') (h : SpatialAlgebra.Unary c' c.minus)
    (e : Unary.seq h g = Unary.id _) : SurjectiveReflection g := by
  refine ⟨fun p x => ⟨(Unary.embedding h p).f x, ?_⟩, fun p a =>
    ⟨decoratedTangleBack (c.signature p) ((h.op p).insert (fun _ => a)), ?_⟩⟩
  · have r := Unary.embedding_seq h g p
    rw [e] at r
    exact congrArg (fun v => v.f x) r.symm
  exact congrArg (fun v => (v.op p).insert (fun _ => a)) e

structure Intertwines (g : ∀ i, ReflectionMap (B i) (B' i)) (j : ReflectionMap c c')
    (U : Operation B c) (U' : Operation B' c') : Prop where
  used : U'.used = U.used
  orderedProfiles {i} (h : i ∈ U.used) (h' : i ∈ U'.used) (p x) :
    reflectionPlacement j p (embeddingAt U p h x) = embeddingAt U' p h' (reflectionPlacement (g i) p x)
  commutes (p a) :
    mapTangle j p (evalAt U p a) =
      evalAt U' p (fun i => mapTangle (g i) p (a i))

variable {g : ∀ i, ReflectionMap (B i) (B' i)} {j : ReflectionMap c c'}
    {U : Operation B c} {U' : Operation B' c'}

namespace Intertwines

lemma minus (U : Operation B c) :
    Intertwines (B' := Color.minus ∘ B) (c' := c.minus)
      (fun _ => Unary.id _) (Unary.id _) U U.minus where
  used := rfl
  orderedProfiles _ _ _ _ := rfl
  commutes _ _ := rfl

lemma fullInterval [Finite J] {r : J → I} (hr : Injective r)
    {U : Operation (fun i => B (r i)) c} {U' : Operation (fun i => B' (r i)) c'}
    (k : Intertwines (fun i => g (r i)) j U U') :
    Intertwines g j (widen hr U) (widen hr U') where
  used := by rw [used_widen,used_widen,k.used]
  commutes p a := k.commutes p (fun i => a (r i))
  orderedProfiles := by
    intro i u u' p x
    obtain ⟨i, h, rfl⟩ : i ∈ r '' U.used := (used_widen hr U) ▸ u
    rw [loc_widen hr h, loc_widen hr (k.used ▸ h)]
    exact k.orderedProfiles h _ p x

variable [Finite I]

abbrev slots (g : ∀ i, ReflectionMap (B i) (B' i)) (i) : Operation (Color.minus ∘ B) (B' i) :=
  Unary.atInput _ i (g i)

omit [Finite I] in
lemma disjointInputs (g : ∀ i, ReflectionMap (B i) (B' i)) : SpatialAlgebra.DisjointUses (slots g) := by
  simp [slots, SpatialAlgebra.DisjointUses, Unary.used_atInput]

lemma use (U' : Operation B' c') (g : ∀ i, ReflectionMap (B i) (B' i)) :
    (U'.sub _ (disjointInputs g)).used = U'.used := by
  ext; simp [Operation.used_sub, slots, Unary.used_atInput]

lemma certify
    (u : U'.used = U.used)
    (k : ∀ p, ∃ a, mapTangle j p (evalAt U p a) =
      evalAt U' p (fun i => mapTangle (g i) p (a i)))
    (r : ∀ i (v : i ∈ U.used) (v' : i ∈ U'.used) p x,
      reflectionPlacement j p (embeddingAt U p v x) = embeddingAt U' p v' (reflectionPlacement (g i) p x)) :
    Unary.post j U.minus = U'.sub _ (disjointInputs g) := by
  refine loc_ext (by rw [Unary.used_post, use, u]; rfl) ?_ ?_
  · intro p
    obtain ⟨a, h⟩ := k p
    exact ⟨fun i => (a i).opposite, h⟩
  intro p i h h'
  have v : i ∈ U.used := by rwa [use,u] at h'
  have v' : i ∈ U'.used := u ▸ v
  have l : i ∈ (slots g i).used := Unary.mem_atInput ..
  rw [loc_sub _ _ _ _ v' l]
  have left :
      embeddingAt (Unary.post j U.minus) p h = reflectionPlacement j p ∘ embeddingAt U p v :=
    congrArg (Manifold.Collars.OrientedEmbedding.f ∘ SpatialAlgebra.Leg.embedding) (Unary.leg_post j U.minus p v)
  have right : embeddingAt (slots g i) p l = reflectionPlacement (g i) p :=
    congrArg (Manifold.Collars.OrientedEmbedding.f ∘ SpatialAlgebra.Leg.embedding) (Unary.leg_atInput (u := Color.minus ∘ B) i (g i) p)
  rw [left, right]
  exact funext (r i v v' p)

end Intertwines

def reflectedTube (j : ReflectionMap c c') (w : TubeChart P c.chamber) : TubeChart P c'.chamber :=
  fun p => reflectionPlacement j p ∘ w p ∘ inversion

lemma chartDomain_back {t z} : z ∈ s.mirror.chartDomain t ↔ inversion z ∈ s.chartDomain t := by
  simpa only [mirror_mirror] using (chartDomain_flip (s := s.mirror) (z := z) (t := t)).symm

lemma reflectedTube_well (j : ReflectionMap c c') {w : TubeChart P c.chamber} {t}
    (h : w.Regular (s.chartDomain t)) :
    (reflectedTube j w).Regular (s.mirror.chartDomain t) :=
  (h.minus (fun _ hz => chartDomain_back.mp hz)).push (j.pp.slot ())

def Matched (j : ReflectionMap c c') (s : PortShape) (t : Option ℕ)
    (w : TubeChart P c.chamber) (w' : TubeChart P c'.chamber) :=
  ∀ p, ∀ z ∈ s.chartDomain t,
    reflectionPlacement j p (w p z) = w' p (inversion z)

lemma reflectedTube_spec (j : ReflectionMap c c') (s t) (w) :
    Matched j s t w (reflectedTube j w) :=
  fun _ z _ => congrArg _ (congrArg _ (inversion_sq z).symm)

namespace Matched

variable {t : Option ℕ} {w : TubeChart P c.chamber} {w' : TubeChart P c'.chamber}
    (m : Matched j s t w w')
include m

lemma rev (p) {z} (hz : z ∈ s.mirror.chartDomain t) :
    reflectionPlacement j p (w p (inversion z)) = w' p z :=
  (m p _ (chartDomain_back.mp hz)).trans (congrArg _ (inversion_sq z))

lemma regular (h : w.Regular (s.chartDomain t)) : w'.Regular (s.mirror.chartDomain t) where
  smoothAlong := by
    apply (reflectedTube_well j h).smoothAlong.congr
    intro z hz
    filter_upwards [((chartDomain_open _ _).preimage continuous_snd).mem_nhds hz] with y k
    exact m.rev _ k
  pos p z hz := ((reflectedTube_well j h).pos p hz).germ
    (((chartDomain_open _ _).eventually_mem hz).mono (fun _ => m.rev p))

lemma clear (h : w.Regular (s.chartDomain t)) (p a) {z} (hz : z ∈ s.chartDomain t) :
    w.Straightens p (frame a) z ↔ w'.Straightens p (frame (mapTangle j p a)) (inversion z) := by
  conv_lhs => rw [← reflectionPlacement_back j]
  exact h.straightens_parameterProjection hz _ _ (reflectionPlacement_here j p _).smoothAt
    (inversion_here z)
    (congrFun axis_flip z) (m.regular h) (chartDomain_flip.mpr hz)
    (((chartDomain_open _ _).eventually_mem hz).mono (m p))

end Matched

variable {s' : PortShape}

structure Opposed (j : ReflectionMap c c') (T : PortCharts c s) (T' : PortCharts c' s') : Prop where
  shape : s' = s.mirror
  surjectiveReflection : SurjectiveReflection j
  matched {n} (h : n < s.count) (h' : n < s'.count) :
    Matched j s (some n) (T.chart h) (T'.chart h')

namespace Opposed

variable {T : PortCharts c s} {T' : PortCharts c' s'}
    (o : Opposed j T T')
include o

lemma clean (g : T.Good) {p a} :
    T.Clean p a ↔ T'.Clean p (mapTangle j p a) := by
  cases o.shape
  constructor
  · intro r n h z hz
    have k := chartDomain_back.mp hz
    exact (inversion_sq z) ▸ (((o.matched h h).clear (g.validTube h) _ _ k).mp
      (r n h _ k))
  · intro r n h z hz
    exact ((o.matched h h).clear (g.validTube h) _ _ hz).mpr
      (r n h _ (chartDomain_flip.mpr hz))

lemma core {p y} : T.Core p y ↔ T'.Core p (reflectionPlacement j p y) := by
  cases o.shape
  constructor
  · rintro k n h ⟨z, hz, e⟩
    exact k n h ⟨_, chartDomain_back.mp hz, reflectionPlacement_inj j p
        (((o.matched h h).rev p hz).trans e)⟩
  · rintro k n h ⟨z, hz, rfl⟩
    exact k n h ⟨_, chartDomain_flip.mpr hz, (o.matched h h p z hz).symm⟩

lemma good (g : T.Good) : T'.Good := by
  cases o.shape
  exact {
    validTube := fun h => (o.matched h h).regular (g.validTube h)
    separate := by
      intro n m h k p z z' hz hz' e
      obtain ⟨rfl, l⟩ := g.separate (chartDomain_back.mp hz) (chartDomain_back.mp hz')
        (reflectionPlacement_inj j p (((o.matched h h).rev p hz).trans
          (e.trans ((o.matched k k).rev p hz').symm)))
      exact ⟨rfl, inversion_sq.injective l⟩
    site := by
      intro p x
      obtain ⟨_, rfl⟩ := o.surjectiveReflection.reflectionPlacement p x
      exact fun r e => g.site (o.core.mpr r) (mirror_strand_iff.mp e)
    disjointNearCore := by
      intro p x
      obtain ⟨x, rfl⟩ := o.surjectiveReflection.reflectionPlacement p x
      intro r
      apply (reflectionPlacement_plot j p x).lift (reflectionPlacement_here j p x)
      filter_upwards [g.disjointNearCore p x (o.core.mpr r)] with y k
      intro n h z hz e
      have h := k n h _ (chartDomain_back.mp hz)
        (reflectionPlacement_inj j _ (((o.matched h h).rev _ hz).trans e))
      rwa [← abs_neg]
    sample := by
      obtain ⟨a, k⟩ := g.sample
      exact ⟨mapFamily j a, fun p => (o.clean g).mp (k p)⟩
  }

end Opposed

variable {R : ∀ i, PortCharts (B i) (x i)} {T : PortCharts c s} {F : Wiring I}
    {x' : I → PortShape} {R' : ∀ i, PortCharts (B' i) (x' i)} {T' : PortCharts c' s'}

lemma TubeOverLine.mirror {t l w} (a : TubeOverLine R T U F t l w)
    (b : CompatibleCharts R T U F)
    (d : Intertwines g j U U')
    (i : ∀ i, Opposed (g i) (R i) (R' i))
    (o : Opposed j T T') :
    TubeOverLine R' T' U' F.mirror t l.reverse (reflectedTube j w) := by
  cases o.shape
  cases funext (fun n => (i n).shape)
  refine {
    line := Wiring.line_reverse a.line
    enabled := by cases t; trivial; exact a.enabled
    regular := reflectedTube_well j a.regular
    root := ?_
    inlet := ?_
    cut := ?_
    through := ?_
  }
  · intro n e h p z hz
    subst t
    exact ((reflectedTube_spec j s _ w).rev p hz).symm.trans
      ((congrArg (reflectionPlacement j p) (a.root rfl h p (chartDomain_back.mp hz))).trans
        ((o.matched h h).rev p hz))
  · intro k n m h u' p z hz
    have u := d.used ▸ u'
    have m := List.mem_reverse.mp m
    rw [← ((i k).matched h h).rev p hz, ← d.orderedProfiles u,
      a.inlet m h u p (chartDomain_back.mp hz)]
    rfl
  · rintro e p z hz k n u' ⟨y, r⟩
    have u := d.used ▸ u'
    obtain ⟨x, rfl⟩ := (i n).surjectiveReflection.reflectionPlacement p y
    have k' : (inversion z).2 = 0 := neg_eq_zero.mpr k
    exact a.cut e p (chartDomain_back.mp hz) k' n u
      ⟨x, reflectionPlacement_inj j p ((d.orderedProfiles u u' p x).trans r)⟩
  · intro p n r z hz
    choose v e using fun k => (i k).surjectiveReflection.mapTangle p (n k)
    have e : n = fun k => mapTangle (g k) p (v k) :=
      funext fun k => (e k).symm
    rw [e] at r
    rw [e, ← d.commutes]
    have hz' := chartDomain_back.mp hz
    have h := a.through (fun k => ((i k).clean (b.dom k)).mpr (r k)) hz'
    exact (inversion_sq z) ▸ ((((reflectedTube_spec j s _ w).clear a.regular p _ hz').mp h))

lemma AdaptedCharts.mirror (b : AdaptedCharts R T U F)
    (d : Intertwines g j U U')
    (i : ∀ i, Opposed (g i) (R i) (R' i))
    (o : Opposed j T T') :
    AdaptedCharts R' T' U' F.mirror := by
  cases o.shape
  cases funext (fun n => (i n).shape)
  refine {
    dom := fun k => (i k).good (b.dom k)
    cod := o.good b.cod
    valid := b.valid.mirror
    used := by
      intro k
      rw [d.used, b.used, ne_eq, ne_eq, mirror_strand_iff]
      rfl
    provide := ?_
  }
  intro t l e h
  obtain ⟨_, e', rfl⟩ := Wiring.mirror_line.mp e
  obtain ⟨_, a⟩ := b.provide e' (by cases t; trivial; exact h)
  exact ⟨_, a.mirror b.toCompatibleCharts d i o⟩

lemma RealizesLayout.mirror [Finite I] {f V}
    (r : RealizesLayout R T U F f V)
    (d : Intertwines g j U U')
    (i : ∀ i, Opposed (g i) (R i) (R' i))
    (o : Opposed j T T') :
    ∃ V', RealizesLayout R' T' U' F.mirror (fun p a => (f p a).mirror) V' ∧
      Unary.post j V.minus = V'.sub _ (Intertwines.disjointInputs g) := by
  cases o.shape
  cases funext (fun n => (i n).shape)
  obtain ⟨V', r'⟩ :=
    RealizesLayout.exists_realizesLayout (r.toAdaptedCharts.mirror d i o) r.movingLayout.mirror
  refine ⟨V', r', Intertwines.certify (r'.cast.trans r.cast.symm) ?_ ?_⟩
  · intro p
    obtain ⟨a, ha⟩ := PortCharts.all_sample r.dom
    have k : All R' p (fun n => mapTangle (g n) p ((a n).get p)) :=
      fun n => ((i n).clean (r.dom n)).mp (ha p n)
    refine ⟨fun n => (a n).get p, ?_⟩
    rw [r.act (ha p), r'.act k, d.commutes]
  · intro n v v' p x₀
    have u := r.cast ▸ v
    rcases (R n).split p x₀ with h | ⟨m,h,z,hz,rfl⟩
    · have k := r.used.mpr ⟨u, (r.dom n).site h⟩
      rw [(r.realizesInput v).core h k, (r'.realizesInput v').core ((i n).core.mp h) (d.used ▸ k)]
      exact d.orderedProfiles _ _ _ _
    · obtain ⟨_, _, _, a, mem⟩ := r.find u h
      rw [(r.realizesInput v).tubeChart h a mem p hz, (i n).matched h h p z hz,
        (r'.realizesInput v').tubeChart h (a.mirror r.toCompatibleCharts d i o) (List.mem_reverse.mpr mem)
          p (chartDomain_flip.mpr hz), shift_flip]
      exact reflectedTube_spec _ _ _ _ p _ (((r.movingLayout.layout p) a.line).portData mem hz)

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
