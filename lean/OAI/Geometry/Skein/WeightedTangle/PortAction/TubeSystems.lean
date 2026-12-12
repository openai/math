import OAI.Geometry.Skein.WeightedTangle.PortAction.ReflectedModels
import OAI.Geometry.Skein.WeightedTangle.PortAction.Reflection

/-!
A system of scaled tubes supplies an equivariant small-scale model near the ports of a decorated
operation.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra (Operation ObjectFamily Unary)
open PortCharts (All)
open OAI.CategoryTheory.DG.SubstitutionSystem

variable {K : ChamberFamily.{0}} {H H' : Topology.Prismᵒᵖ} {v w : ScaleFamily}
  [Finite I] {x : I → ExtendedSitePresheaf K H} {c : ExtendedSitePresheaf K H}

namespace ScaleFamily

def Below (w v : ScaleFamily) := ∀ p, ∃ q, w.scale p ≤ v.scale q

lemma Below.refl (v : ScaleFamily) : Below v v := fun p => ⟨p, le_rfl⟩

lemma Below.trans {u : ScaleFamily} (h : Below u v) (g : Below v w) :
    Below u w := by
  intro p
  obtain ⟨q, a⟩ := h p
  obtain ⟨t, b⟩ := g q
  exact ⟨t, a.trans b⟩

lemma below_of (f : v ⟶ w) : Below w v :=
  fun p => ⟨_, (f.ok p).symm.le⟩

lemma below_pointAtScale {r : Scale} : Below v (pointAtScale r) ↔ ∀ p, v.scale p ≤ r :=
  ⟨fun h p => (h p).choose_spec, fun h p => ⟨Topology.Prism.unit.point, h p⟩⟩

def Always (p : ScaleFamily → Prop) (v : ScaleFamily) := ∀ w, Below w v → p w

lemma Always.now {p} (h : Always p v) : p v := h _ (.refl _)

def EventuallyBelow (p : ScaleFamily → Prop) := ∃ r : Scale, Always p (pointAtScale r)

lemma eventuallyBelow {p} {r : Scale} (h : ∀ v : ScaleFamily, (∀ z, v.scale z ≤ r) → p v) :
    EventuallyBelow p := ⟨r, fun v a => h v (below_pointAtScale.mp a)⟩

def smallScaleFilter : Filter ScaleFamily where
  sets := {s | EventuallyBelow (· ∈ s)}
  univ_sets := ⟨⟨1/2, by constructor <;> norm_num⟩, fun _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨r, h⟩ k
    exact ⟨r, fun _ a => k (h _ a)⟩
  inter_sets := by
    rintro _ _ ⟨r, h⟩ ⟨s, k⟩
    exact ⟨min r s, fun _ a =>
      ⟨h _ (a.trans (below_pointAtScale.mpr fun _ => min_le_left _ _)),
       k _ (a.trans (below_pointAtScale.mpr fun _ => min_le_right _ _))⟩⟩

lemma eventually_scale_le (r : Scale) :
    ∀ᶠ v in smallScaleFilter, ∀ z, v.scale z ≤ r :=
  eventuallyBelow (r := r) fun _ h => h

lemma below_bridge (v : ScaleFamily) (r : Scale) :
    Below (bridge r v) (pointAtScale r) ∨ Below (bridge r v) v := by
  by_cases h : ∀ z, v.scale z ≤ r
  · exact Or.inl (below_pointAtScale.mpr fun z =>
      (interpolate_eq _ _ _).elim (fun l => l.trans (h (Topology.Prism.left z))) id)
  · push Not at h
    obtain ⟨q, h⟩ := h
    right
    intro z
    rcases interpolate_eq (v.scale (Topology.Prism.left z)) r (Topology.Prism.right z) with k|k
    · exact ⟨_, k⟩
    · exact ⟨q, k.trans h.le⟩

lemma eventuallyStable_always {p : ScaleFamily → Prop} (h : ∀ᶠ v in smallScaleFilter, p v) :
    EventuallyStable (Always p) where

  eventually_holds := by
    obtain ⟨r, u⟩ := h
    exact (eventually_le_atBot r).mono (fun _ a _ b =>
      u _ (b.trans (below_pointAtScale.mpr fun _ => a)))
  bridge {r v} g k _ b :=
    (below_bridge v r).elim (fun e => g _ (b.trans e)) (fun e => k _ (b.trans e))

end ScaleFamily

abbrev stageProductParameter (H : Topology.Prismᵒᵖ) (v : ScaleFamily) := productParameter (H, v)

abbrev castList (v : ScaleFamily) (x : I → ExtendedSitePresheaf K H) :=
  associatedBareSite (H, v) ∘ x

abbrev ScaledOperation (v : ScaleFamily) (x : I → ExtendedSitePresheaf K H)
    (c : ExtendedSitePresheaf K H) :=
  SpatialAlgebra.Operation (castList v x) (associatedBareSite (H, v) c)

abbrev productMap (e : H ⟶ H') (j : v ⟶ w) :
    stageProductParameter H' w ⟶ stageProductParameter H v :=
  Topology.Prism.prodMap e.unop j.re

namespace DecoratedOp

def base (W : DecoratedOp x c) (v : ScaleFamily) : ScaledOperation v x c :=
  W.underlyingOp.operationFamily.pull (parameterProjection (H, v))

lemma eval_strand (W : DecoratedOp x ExtendedSite.strand) (v : ScaleFamily) (p a) :
    evalAt (W.base v) p a = ThroughStrand.verticalArc := by
  rw [base, strand_eq_unit]
  change ((ThroughStrand.unit (fun i => (x i).interior)).admissibleOp
      (parameterProjection (H, v) p)).pack.insert _ = _
  simp only [ThroughStrand.unit, RegularOp.pack_null]
  exact ThroughStrand.all_sample

lemma base_var (x : I → ExtendedSitePresheaf K H) (i : I) (k : (x i).shape ≠ PortShape.strand)
    (v : ScaleFamily) :
    (var x i).base v = SpatialAlgebra.Operation.var _ i := by
  rw [base, underlyingOp_var x i k, PartialOp.operationFamily_var]
  rfl

variable {J : Type} [Finite J] {y : J → ExtendedSitePresheaf K H}

lemma base_sub (W : DecoratedOp x c) (V : ∀ i, DecoratedOp y (x i))
    (h) (v : ScaleFamily) :
    (W.sub V h).base v = (W.base v).sub (fun i => (V i).base v) (separate h) := by
  simp only [base, sub, PartialOp.operationFamily_sub]
  rfl

lemma base_send {r : I → J} (hr : Injective r) (W : DecoratedOp (fun i => y (r i)) c)
    (v : ScaleFamily) :
    (W.send hr).base v = widen (D := castList v y) hr (W.base v) := by
  simp only [base, W.underlyingOp_send hr, PartialOp.send, PartialOp.operationFamily_sub, PartialOp.operationFamily_var]
  rfl

end DecoratedOp

structure TubeSystem (K : ChamberFamily.{0}) where
  portCharts {H : Topology.Prismᵒᵖ} (c : ExtendedSitePresheaf K H) (v : ScaleFamily) : PortCharts (associatedBareSite (H, v) c) c.shape
  rebase {H H' : Topology.Prismᵒᵖ} {v w : ScaleFamily} (c : ExtendedSitePresheaf K H)
    (e : H ⟶ H') (j : v ⟶ w) :
    portCharts (c.pull e.unop) w = (portCharts c v).pull (productMap e j)
  validStrand (H : Topology.Prismᵒᵖ) (v : ScaleFamily) : (portCharts (H := H) ExtendedSite.strand v).Good
  verticalArc (H : Topology.Prismᵒᵖ) (v : ScaleFamily) (p) :
    (portCharts (H := H) ExtendedSite.strand v).Clean p ThroughStrand.verticalArc

namespace TubeSystem
variable (A : TubeSystem K)

abbrev orderedProfiles (x : I → ExtendedSitePresheaf K H) (v : ScaleFamily) :=
  fun i => A.portCharts (x i) v

abbrev ValidCharts (c : ExtendedSitePresheaf K H) (v : ScaleFamily) := (A.portCharts c v).Good

abbrev Admissible (c : ExtendedSitePresheaf K H) := ScaleFamily.Always (A.ValidCharts c)

abbrev Adapted (W : DecoratedOp x c) (v : ScaleFamily) :=
  AdaptedCharts (A.orderedProfiles x v) (A.portCharts c v) (W.base v) W.wiring

abbrev UniformlyAdapted (W : DecoratedOp x c) := ScaleFamily.Always (A.Adapted W)

abbrev RealizesLayout (W : DecoratedOp x c) (f : stageProductParameter H v → ProfileAssignment I)
    (g : ScaledOperation v x c) :=
  PortAction.RealizesLayout (A.orderedProfiles x v) (A.portCharts c v) (W.base v) W.wiring f g

structure EventuallyAdapted (A : TubeSystem K) : Prop where
  validCharts {H : Topology.Prismᵒᵖ} (c : ExtendedSitePresheaf K H) : ∀ᶠ v in ScaleFamily.smallScaleFilter, A.ValidCharts c v
  adapted {H : Topology.Prismᵒᵖ} {I : Type} [Finite I] {x : I → ExtendedSitePresheaf K H} {c}
    (W : DecoratedOp x c) : ∀ᶠ v in ScaleFamily.smallScaleFilter, A.Adapted W v

structure IsRealization (W : DecoratedOp x c) (g : ScaledOperation v x c) : Prop where
  uniformlyAdapted : A.UniformlyAdapted W v
  realizesLayout : ∃ f, A.RealizesLayout W f g

lemma compatibleCharts (W : DecoratedOp x c) (hx : ∀ i, A.ValidCharts (x i) v)
    (hc : A.ValidCharts c v) :
    CompatibleCharts (A.orderedProfiles x v) (A.portCharts c v) (W.base v) W.wiring :=
  ⟨hx, hc, W.valid, W.mem_dom⟩

lemma strand_admissible (H : Topology.Prismᵒᵖ) (v : ScaleFamily) :
    A.Admissible (H := H) ExtendedSite.strand v :=
  fun _ _ => A.validStrand _ _

lemma strand_adapted (W : DecoratedOp x c) (solo : c.shape = strand)
    (hx : ∀ i, A.ValidCharts (x i) v) : A.Adapted W v := by
  obtain rfl := ExtendedSite.strand_iff.mp solo
  refine (A.compatibleCharts W hx (A.validStrand H v)).adaptedCharts_strand solo (fun p a _ => ?_)
  rw [DecoratedOp.eval_strand]
  exact A.verticalArc H v p

lemma realizesLayout_var (hx : ∀ i, A.ValidCharts (x i) v) (i : I) :
    A.RealizesLayout (DecoratedOp.var x i) (fun _ _ => .refl) (SpatialAlgebra.Operation.var (castList v x) i) := by
  by_cases h : (x i).shape = strand
  · exact RealizesLayout.var_strand h (A.strand_adapted _ h hx)
  rw [TubeSystem.RealizesLayout, DecoratedOp.base_var x i h]
  exact RealizesLayout.var_site (R := A.orderedProfiles x v) hx i h

lemma var_isRealization (hx : ∀ i, A.Admissible (x i) v) (i : I) :
    A.IsRealization (DecoratedOp.var x i) (SpatialAlgebra.Operation.var (castList v x) i) :=
  ⟨fun _ b => (A.realizesLayout_var (fun j => hx j _ b) i).toAdaptedCharts,
    ⟨_, A.realizesLayout_var (fun j => (hx j).now) i⟩⟩

variable {A} {W : DecoratedOp x c} {g : ScaledOperation v x c}
  {J : Type} [Finite J] {y : J → ExtendedSitePresheaf K H}

lemma IsRealization.support (a : A.IsRealization W g) : g.used = W.used :=
  a.realizesLayout.choose_spec.cast

lemma IsRealization.sub {V : ∀ i, DecoratedOp y (x i)} {k : ∀ i, ScaledOperation v y (x i)}
    (a : A.IsRealization W g) (b : ∀ i, A.IsRealization (V i) (k i))

    (hy : ∀ j, A.Admissible (y j) v) (p q) :
    A.IsRealization (W.sub V p) (g.sub k q) where
  uniformlyAdapted _ h := by
    rw [Adapted, DecoratedOp.base_sub]
    exact (a.uniformlyAdapted _ h).splice (fun i => (b i).uniformlyAdapted _ h)
      (DecoratedOp.separate p) (fun j => hy j _ h) p
  realizesLayout := by
    obtain ⟨C⟩ := substitutionAdapter_exists (fun i => (V i).valid) p
    obtain ⟨_, r⟩ := a.realizesLayout
    simp only [TubeSystem.RealizesLayout, DecoratedOp.base_sub]
    exact ⟨_, r.splice (fun i => (b i).realizesLayout.choose_spec)
      (DecoratedOp.separate p) q (fun j => (hy j).now) p C⟩

lemma IsRealization.focus {r : I → J} (hr : Injective r)
    (W : DecoratedOp (fun i => y (r i)) c) (g : ScaledOperation v (fun i => y (r i)) c)
    (a : A.IsRealization (W.send hr) (widen (D := castList v y) hr g)) :
    A.IsRealization W g where
  uniformlyAdapted _ h := by
    have b := a.uniformlyAdapted _ h
    rw [Adapted, DecoratedOp.base_send, DecoratedOp.wiring_send] at b
    exact b.focus hr W.valid
  realizesLayout := by
    obtain ⟨_, b⟩ := a.realizesLayout
    rw [TubeSystem.RealizesLayout, DecoratedOp.base_send, DecoratedOp.wiring_send] at b
    exact ⟨_, b.focus hr W.valid⟩

omit [Finite I] in
lemma orderedProfiles_pull (A : TubeSystem K) (x : I → ExtendedSitePresheaf K H) (e : H ⟶ H')
    (j : v ⟶ w) :
    A.orderedProfiles (fun i => (x i).pull e.unop) w =
      fun i => (A.orderedProfiles x v i).pull (productMap e j) :=
  funext fun i => A.rebase (x i) e j

lemma carried (h : A.Admissible c v) (e : H ⟶ H') (j : v ⟶ w) :
    A.Admissible (c.pull e.unop) w := by
  intro u b
  rw [ValidCharts, A.rebase c e (𝟙 u)]
  exact (h u (b.trans (ScaleFamily.below_of j))).pull _

lemma RealizesLayout.index {f} (h : A.RealizesLayout W f g) (e : H ⟶ H') (j : v ⟶ w) :
    A.RealizesLayout (W.pull e.unop) (fun p => f (productMap e j p)) (g.pull (productMap e j)) := by
  rw [TubeSystem.RealizesLayout, A.rebase c e j, A.orderedProfiles_pull x e j]
  exact h.pull (productMap e j)

lemma IsRealization.index (h : A.IsRealization W g) (e : H ⟶ H') (j : v ⟶ w) :
    A.IsRealization (W.pull e.unop) (g.pull (productMap e j)) where
  uniformlyAdapted u b := by
    rw [Adapted, A.rebase c e (𝟙 u), A.orderedProfiles_pull x e (𝟙 u)]
    exact (h.uniformlyAdapted u (b.trans (ScaleFamily.below_of j))).pull (productMap e (𝟙 u))
  realizesLayout := ⟨_, h.realizesLayout.choose_spec.index e j⟩

def smallScaleModel (A : TubeSystem K) : SmallScaleModel K where
  admissible i c := A.Admissible c i.2
  ok _ {_ _} w g := A.IsRealization w g
  support := IsRealization.support
  var_ok _ := A.var_isRealization
  sub_ok _ hy _ _ _ a b := a.sub b hy _ _
  focus {_} x {_} _ hr {_} _ _ :=  IsRealization.focus (y:=x.color) hr
  carried f _ h := carried h f.1 f.2
  pull_ok {_ _} f {_ _} _ _ _ _ h := h.index f.1 f.2

lemma UniformlyAdapted.possible (h : A.UniformlyAdapted W v) :
    ∃ g : ScaledOperation v x c, A.IsRealization W g := by
  obtain ⟨_, u⟩ := Layout.exists_profileAssignment W.valid
  obtain ⟨_, t⟩ := RealizesLayout.exists_realizesLayout h.now (MovingLayout.const u)
  exact ⟨_, h, ⟨_, t⟩⟩

lemma UniformlyAdapted.dom (h : A.UniformlyAdapted W v) (i) : A.Admissible (x i) v :=
  fun _ b => (h _ b).dom i

lemma UniformlyAdapted.cod (h : A.UniformlyAdapted W v) : A.Admissible c v :=
  fun _ b => (h _ b).cod

lemma EventuallyAdapted.eventuallyStable_uniformlyAdapted (h : A.EventuallyAdapted) (W : DecoratedOp x c) :
    ScaleFamily.EventuallyStable (A.UniformlyAdapted W) :=
  ScaleFamily.eventuallyStable_always (h.adapted W)

open SmallScaleModel

lemma covers {x : TermContext (ExtendedSitePresheaf K H)} {c} (W : Term x c)
    (g : ScaledOperation v x.color c) :
    A.smallScaleModel.Covers W g ↔ A.IsRealization W g :=
  ⟨fun h => h.2.2, fun h => ⟨h.uniformlyAdapted.dom, h.uniformlyAdapted.cod, h⟩⟩

lemma fits {x : TermContext (IndexedSitePresheaf K H)} {c} (t : Term x c) :
    A.UniformlyAdapted (((PortAction.includeSites K).map H).term t) v ↔
      A.smallScaleModel.Fits t v := by
  let W := ((PortAction.includeSites K).map H).term t
  refine Iff.trans ?_ (covers W _).symm
  exact ⟨fun h => ⟨h, ⟨_, h.now.realizesLayout_plain (fun i _ => (x.color i).extendedSite_ne)⟩⟩,
    IsRealization.uniformlyAdapted⟩

open ScaleFamily

abbrev pullAlongScale (j : v ⟶ w) (g : ScaledOperation v x c) : ScaledOperation w x c :=
  g.pull (productMap (𝟙 H) j)

lemma RealizesLayout.lower {f} (a : A.RealizesLayout W f g) (j : v ⟶ w) :
    A.RealizesLayout W (fun p => f (productMap (𝟙 H) j p)) (pullAlongScale j g) :=
  a.index (𝟙 H) j

section bridge

variable {r : Scale}
  {b : ScaledOperation (pointAtScale r) x c}

abbrev toScale : stageProductParameter H (bridge r v) ⟶ stageProductParameter H v :=
  Topology.Prism.prodMap (𝟙 _) (Topology.Prism.fst v.span Topology.Prism.interval)

abbrev toConstantScale :
    stageProductParameter H (bridge r v) ⟶ stageProductParameter H (pointAtScale r) :=
  Topology.Prism.prodMap (𝟙 _) (Topology.Prism.const _ Topology.Prism.unit.point)

abbrev interpolationTime : stageProductParameter H (bridge r v) ⟶ Topology.Prism.interval :=
  Topology.Prism.snd _ _ ≫ Topology.Prism.snd v.span Topology.Prism.interval

lemma fade_plot :
    PlotScalar (fun p : stageProductParameter H (bridge r v) => (interpolationTime p).val) :=
  plotVal_coord.reindex interpolationTime

/-- Chosen representatives are not natural. -/
abbrev interpolateLayouts (f : stageProductParameter H v → ProfileAssignment I)
    (k : stageProductParameter H (pointAtScale r) → ProfileAssignment I)
      (p : stageProductParameter H (bridge r v)) : ProfileAssignment I :=
  fun a => (f (toScale p) a).blend (k (toConstantScale p) a) (interpolationTime p).val
    (interpolationTime p).prop

def Interpolates (A : TubeSystem K) (W : DecoratedOp x c) (g : ScaledOperation v x c)
    (b : ScaledOperation (pointAtScale r) x c) (d : ScaledOperation (bridge r v) x c) :=
  ∃ f k, A.RealizesLayout W f g ∧ A.RealizesLayout W k b ∧ A.RealizesLayout W
    (interpolateLayouts f k) d

lemma EventuallyAdapted.exists_interpolation (h : A.EventuallyAdapted) (m : A.IsRealization W g)
    (n : A.IsRealization W b) :
    ∃ d, A.IsRealization W d ∧ A.Interpolates W g b d := by
  obtain ⟨f, u⟩ := m.realizesLayout
  obtain ⟨k, t⟩ := n.realizesLayout
  have s := (h.eventuallyStable_uniformlyAdapted W).bridge n.uniformlyAdapted m.uniformlyAdapted
  obtain ⟨d, e⟩ := RealizesLayout.exists_realizesLayout s.now
    ((u.movingLayout.pull toScale).blend (t.movingLayout.pull toConstantScale)
      fade_plot (fun p => (interpolationTime p).prop))
  exact ⟨d, ⟨s, ⟨_, e⟩⟩, f, k, u, t, e⟩

namespace Interpolates

variable {d : ScaledOperation (bridge r v) x c}

lemma unique {d' : ScaledOperation (bridge r v) x c}
    (h : A.Interpolates W g b d) (h' : A.Interpolates W g b d') : d = d' := by
  obtain ⟨f, k, u, t, e⟩ := h
  obtain ⟨f', k', u', t', e'⟩ := h'
  exact (e.eq_iff e').mpr fun p a ha _ hz =>
    congrArg₂ (mix (interpolationTime p).val)
      ((u.eq_iff u').mp rfl (toScale p) a ha hz)
      ((t.eq_iff t').mp rfl (toConstantScale p) a ha hz)

lemma lower (h : A.Interpolates W g b d) (j : v ⟶ w) :
    A.Interpolates W (pullAlongScale j g) b (pullAlongScale ((interpolationFunctor r).map j)
        d) := by
  obtain ⟨_, _, u, t, e⟩ := h
  exact ⟨_, _, u.lower j, t, e.lower ((interpolationFunctor r).map j)⟩

lemma zero (h : A.Interpolates W g b d) :
    pullAlongScale ((ScaleFamily.back r).app v) d = g := by
  obtain ⟨_, _, u, _, e⟩ := h
  have eq (x y : ℝ) : mix 0 x y = x := by simp [mix]
  exact ((e.lower ((ScaleFamily.back r).app v)).eq_iff u).mpr
    fun _ _ _ _ _ => eq _ _

lemma one (h : A.Interpolates W g b d) :
    pullAlongScale ((forth r).app v) d = pullAlongScale ((root r).app v) b := by
  obtain ⟨_, _, _, t, e⟩ := h
  have eq (x y : ℝ) : mix 1 x y = y := by simp [mix]
  exact ((e.lower ((forth r).app v)).eq_iff (t.lower ((root r).app v))).mpr
    fun _ _ _ _ _ => eq _ _

end Interpolates
end bridge

lemma EventuallyAdapted.contractible (h : A.EventuallyAdapted)
    {x : TermContext (ExtendedSitePresheaf K H)} {c} (W : Term x c) :
    ContractibleAtSmallScales (A.smallScaleModel.realizationsOf W) where
  eventually_nonempty := (h.eventuallyStable_uniformlyAdapted W).eventually_holds.mono fun _ s =>
    let ⟨g, u⟩ := UniformlyAdapted.possible s
    ⟨⟨g, (covers W g).mpr u⟩⟩
  scaleContraction r b := by
    let F := A.smallScaleModel.realizationsOf W
    have step (v) (g : F.obj v) :
        ∃ d : F.obj ((interpolationFunctor r).obj v), A.Interpolates W g.1 b.1 d.1 := by
      obtain ⟨d, u, t⟩ := h.exists_interpolation ((covers W _).mp g.2) ((covers W _).mp b.2)
      exact ⟨⟨d, (covers W d).mpr u⟩, t⟩
    choose d t using step
    exact ⟨⟨d, fun j g => Subtype.ext (((t _ g).lower j).unique (t _ (F.map j g))),
      fun _ g => Subtype.ext (t _ g).zero,
      fun _ g => Subtype.ext (t _ g).one⟩⟩

lemma EventuallyAdapted.smallScaleExistence (h : A.EventuallyAdapted) :
    A.smallScaleModel.SmallScaleExistence where
  able c := eventuallyStable_always (h.validCharts c)
  operations := h.contractible
  plain t := EventuallyStable.of (h.eventuallyStable_uniformlyAdapted _) (fun _ => TubeSystem.fits t)

end TubeSystem

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra (Operation ObjectFamily Unary)
open PortCharts (All)
open OAI.CategoryTheory.DG.SubstitutionSystem

variable {K : ChamberFamily.{0}} {H : Topology.Prismᵒᵖ} {v : ScaleFamily}

section

variable {K₁ : ChamberFamily.{0}} {x : TermContext (ExtendedSitePresheaf K₁ H)}
  {c : ExtendedSitePresheaf K₁ H}

def FixesSites (s : x ⟶ x) :=
  ∀ i, (x.color i).shape ≠ strand → s.term i = var x i

lemma FixesSites.fixed {s : x ⟶ x} (h : FixesSites s) (W : Term x c) (v : ScaleFamily) :
    DecoratedOp.base (substitute s W) v = DecoratedOp.base W v := by
  have e : DecoratedOp.underlyingOp (substitute s W) = DecoratedOp.underlyingOp W :=
    DecoratedOp.underlyingOp_sub_site W _ s.apart h
  rw [DecoratedOp.base, DecoratedOp.base, e]

lemma narrow (x : TermContext (ExtendedSitePresheaf K₁ H)) :
    ∃ (m : ℕ) (r : Fin m → x.Pos) (hr : Function.Injective r),
      StrandGrammar.Sites (x.pre r) ∧ ∃ s, FixesSites (x.pick r hr ≫ s) := by
  obtain ⟨_, ⟨a⟩⟩ := StrandGrammar.SiteInjection.exists_siteInjection x
  let b : StrandGrammar.SiteInjection x (x.pre a.read) :=
    ⟨a.read, a.injective, fun _ => rfl, a.image⟩
  refine ⟨_, _, a.injective, b.sites, b.fill, ?_⟩
  exact b.skip_fill

end

variable {x : TermContext (ExtendedSitePresheaf (ChamberFamily.inputPoints K) H)}
  {c : ExtendedSitePresheaf (ChamberFamily.inputPoints K) H}

abbrev compareReflection (c : ExtendedSitePresheaf (ChamberFamily.inputPoints K) H)
    (v : ScaleFamily) :
    ReflectionMap (associatedBareSite (H, v) c) (associatedBareSite (H, v) c.minus) :=
      comparisonToReflection (H, v) c

lemma reflection_surjective (c : ExtendedSitePresheaf (ChamberFamily.inputPoints K) H)
    (v : ScaleFamily) :
    SurjectiveReflection (compareReflection c v) :=
  surjectiveReflection_of _ _ (inverseReflection_seq (i := (H, v)) c)

abbrev reflectSites (K : ChamberFamily.{0}) (H : Topology.Prismᵒᵖ) :=
  (extendedSitePresheafMinus K).map H

lemma FixesSites.flip {s : x ⟶ x} (h : FixesSites s) :
    FixesSites ((reflectSites K H).raw.map s) := by
  intro i site
  change (x.color i).minus.shape ≠ strand at site
  rw [ExtendedSite.shape_minus, ne_eq, mirror_strand_iff] at site
  exact (congrArg (reflectSites K H).term (h i site)).trans ((reflectSites K H).variable_eq x i)

def Equivariant (v : ScaleFamily) (W : Term x c) :=
  Intertwines (fun i => compareReflection (x.color i) v) (compareReflection c v)
    (DecoratedOp.base W v) (DecoratedOp.base ((reflectSites K H).term W) v)

namespace Equivariant

lemma of_bind {s : x ⟶ x} (h : FixesSites s) (W : Term x c) :
    Equivariant v (substitute s W) → Equivariant v W := by
  unfold Equivariant
  rw [h.fixed, term_bind, h.flip.fixed]
  exact id

lemma pick {m} (r : Fin m → x.Pos) (hr : Function.Injective r)
    (W : Term (x.pre r) c) (a : Equivariant v W) :
    Equivariant v (substitute (x.pick r hr) W) := by
  rw [Equivariant, substitute, SmallScaleModel.AdmissibleOp.via_pick]

  change Intertwines _ _ ((DecoratedOp.send (r := r) (y := x.color) W hr).base v)
    ((DecoratedOp.send (r := r) (y := (x.post ExtendedSite.minus).color) ((reflectSites K H).term (x := x.pre r) W) hr).base v)
  rw [DecoratedOp.base_send, DecoratedOp.base_send]
  exact Intertwines.fullInterval hr a

lemma bare (v : ScaleFamily) {y : TermContext (IndexedSitePresheaf (ChamberFamily.inputPoints K) H)}
    {d}
    (t : Term y d) :
    Equivariant v (((includeSites _).map H).term t) := by
  erw [Equivariant, reflectSites, includeSites_minus_term K H y d t]
  change Intertwines _ _ ((PartialOp.operationFamily t).pull (parameterProjection (H, v)))
    ((PartialOp.minus t).operationFamily.pull (parameterProjection (H, v)))
  rw [PartialOp.operationFamily_minus]
  exact Intertwines.minus ((PartialOp.operationFamily t).pull (parameterProjection (H, v)))

lemma sites (v : ScaleFamily) (hx : StrandGrammar.Sites x) (hc : c.shape ≠ strand) (W : Term x c) :
    Equivariant v W := by
  have k := includeSites_leaf (ChamberFamily.inputPoints K) H
  choose b e using fun i => (k.image _).mpr (hx i)
  let y : TermContext (IndexedSitePresheaf (ChamberFamily.inputPoints K) H) := ⟨_, b⟩
  have src :
      ∃ z : TermContext (IndexedSitePresheaf (ChamberFamily.inputPoints K) H),
        z.post IndexedSite.extendedSite = x :=
    ⟨y, congrArg (TermContext.mk _) (funext e)⟩
  obtain ⟨z, rfl⟩ := src
  obtain ⟨d, rfl⟩ := (k.image _).mpr hc
  obtain ⟨t, rfl⟩ := (k.resolvedTangle z d).2 W
  exact bare v t

lemma site (v : ScaleFamily) (hc : c.shape ≠ strand) (W : Term x c) :
    Equivariant v W := by
  obtain ⟨_, r, hr, sites', _, k⟩ := narrow x
  apply of_bind k
  rw [← bind_bind]
  exact pick r hr _ (sites v sites' hc _)

end Equivariant

section

variable {K₁ : ChamberFamily.{0}} [Finite I] {y : I → ExtendedSitePresheaf K₁ H}

lemma strand_base_used (W : DecoratedOp y ExtendedSite.strand) (v : ScaleFamily) :
    (W.base v).used = ∅ := by
  rw [DecoratedOp.base, W.strand_eq_unit]
  rfl

end

namespace TubeSystem

def Equivariant (A : TubeSystem (ChamberFamily.inputPoints K)) :=
  ∀ {H : Topology.Prismᵒᵖ} (c : ExtendedSitePresheaf (ChamberFamily.inputPoints K) H)
    (v : ScaleFamily),
    Opposed (compareReflection c v) (A.portCharts c v) (A.portCharts c.minus v)

namespace Equivariant

variable {A : TubeSystem (ChamberFamily.inputPoints K)} (k : A.Equivariant)
include k

lemma verticalArc_admissible (H : Topology.Prismᵒᵖ) (v : ScaleFamily) (p) :
    mapTangle (compareReflection (K := K) (H := H) ExtendedSite.strand v) p
      ThroughStrand.verticalArc = ThroughStrand.verticalArc :=
  (A.validStrand H v).unique rfl (((k (H := H) ExtendedSite.strand v).clean (A.validStrand H v)).mp
    (A.verticalArc H v p)) (A.verticalArc H v p)

lemma equivariant (W : Term x c) (v : ScaleFamily) : PortAction.Equivariant v W := by
  by_cases hc : c.shape = strand
  · obtain rfl := ExtendedSite.strand_iff.mp hc
    let W' : Term (x.post ExtendedSite.minus) ExtendedSite.strand := (reflectSites K H).term W
    change Intertwines _ _ _ (DecoratedOp.base W' v)
    refine ⟨(strand_base_used W' v).trans (strand_base_used W v).symm, ?_, ?_⟩
    · intro i h
      rw [strand_base_used W] at h
      cases h
    · intro p a
      rw [DecoratedOp.eval_strand W, DecoratedOp.eval_strand W']
      exact k.verticalArc_admissible H v p
  exact Equivariant.site v hc W

lemma reverse {W : Term x c} {g : ScaledOperation v x.color c}
    (a : A.IsRealization W g) :
    ∃ g', A.IsRealization ((reflectSites K H).term W) g' ∧ IntertwinesReflection (i := (H, v))
      (x := x) (c := c) g g' := by
  obtain ⟨_, s⟩ := a.realizesLayout
  obtain ⟨_, s', e⟩ := s.mirror (k.equivariant W v)
    (fun i => k (x.color i) v) (k c v)
  exact ⟨_, ⟨fun w b => (a.uniformlyAdapted w b).mirror (k.equivariant W w)
    (fun i => k (x.color i) w) (k c w), ⟨_, s'⟩⟩, e⟩

lemma reflected : A.smallScaleModel.ReflectionStable where
  admissible_reflect c _ b := (k _ _).good (c.admissible _ b)
  lift_reflection p := k.reverse (W := p.decoratedOp) p.ok

end Equivariant

abbrev pointPrism := Opposite.op Topology.Prism.unit

abbrev constantSite (j : K.Index) (s : WeightedTangle.Site (K.chamber j)) :
    ExtendedSitePresheaf K pointPrism :=
  ExtendedSite.site j (.const s)

abbrev strandTube (A : TubeSystem K) (v : ScaleFamily) (p : stageProductParameter pointPrism v) :
    PortCoordinates → Manifold.Collars.planeCylinder.inside.X :=
  (A.portCharts (H := pointPrism) ExtendedSite.strand v).chart
    (show 0 < strand.count from Nat.zero_lt_succ _) p

abbrev portTube (A : TubeSystem K) {j : K.Index} {s : WeightedTangle.Site (K.chamber j)}
    (n : s.ports) (v : ScaleFamily) (p : stageProductParameter pointPrism v) :=
  (A.portCharts (constantSite j s) v).chart n.isLt p

def WithinEquivariantModels (a : Port M) (ε : ℝ) (w : PortCoordinates → M.inside.X)
    (d : Set PortCoordinates) :=
  ∀ z ∈ d, ∃ (y : Plane) (t : OpenUnit), ‖y‖ < ε ∧ t.val < ε ∧
    w z = a.half (y, t) ∧ (z.1 = 0 → y = 0)

structure ApproximatesPorts (A : TubeSystem K) : Prop where
  spine (v : ScaleFamily) (p : stageProductParameter pointPrism v) (x : Manifold.Collars.planeCylinder.inside.X) :
    ∃ z ∈ strand.chartDomain (some 0), A.strandTube v p z = x ∧
      (x.1 = ThroughStrand.centralFrame.pt → z.1 = 0)
  pure (j : K.Index) (s : WeightedTangle.Site (K.chamber j)) (a : DecoratedTangle s.boundary) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, ∀ p, (A.portCharts (constantSite j s) v).Clean p a
  tight (j : K.Index) (s : WeightedTangle.Site (K.chamber j)) (n : s.ports) (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, ∀ p,
      WithinEquivariantModels (s.port n) ε (A.portTube n v p) ((constantSite j s).shape.chartDomain (some n))

end TubeSystem

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
