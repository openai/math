import OAI.Geometry.Skein.WeightedTangle.PortAction.AdaptedCharts

/-!
Charts realize the inputs of a layout. The conditions depend only on the inputs used by the
operation and are stable under pullback.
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

structure RealizesInput (R : ∀ i, PortCharts (B i) (x i)) (T : PortCharts c s)
    (U : Operation B c) (F : Wiring I) (f : P → ProfileAssignment I)
    (i : I) (e : P → Interior (B i) → Interior c) : Prop where
  core {p a} (k : (R i).Core p a) (u : i ∈ U.used) :
    e p a = embeddingAt U p u a
  tubeChart {n} (h : n < (x i).count) {t l w}
    (o : TubeOverLine R T U F t l w) (m : ⟨i, n⟩ ∈ l)

    (p) {z} (hz : z ∈ (x i).chartDomain (some n)) :
    e p ((R i).chart h p z) = w p (shift (f p ⟨i, n⟩) z)

structure RealizesLayout (R : ∀ i, PortCharts (B i) (x i)) (T : PortCharts c s)
    (U : Operation B c) (F : Wiring I) (f : P → ProfileAssignment I) (V : Operation B c) : Prop
    extends AdaptedCharts R T U F where
  movingLayout : MovingLayout x s F f
  cast : V.used = F.used
  act {p a} (r : All R p a) : evalAt V p a = evalAt U p a
  realizesInput {i} (v : i ∈ V.used) : RealizesInput R T U F f i (fun p => embeddingAt V p v)

variable {R : ∀ i, PortCharts (B i) (x i)} {T : PortCharts c s} {U : Operation B c}
  {F : Wiring I} {f : P → ProfileAssignment I} {t : Option ℕ} {l : List (InputPort I)}
    {w : TubeChart P c.chamber}

namespace RealizesInput
variable {i : I} {e : P → Interior (B i) → Interior c}
    (b : AdaptedCharts R T U F) (d : MovingLayout x s F f) (v : i ∈ F.used)
include b d

/-- It suffices to verify the window equation on chosen outlets. -/
lemma from_one
    (k : ∀ p a, (R i).Core p a → ∀ u : i ∈ U.used, e p a = embeddingAt U p u a)
    (r : ∀ n (h : n < (x i).count), ∃ t l w, TubeOverLine R T U F t l w ∧ ⟨i, n⟩ ∈ l ∧
      ∀ p, ∀ z ∈ (x i).chartDomain (some n), e p ((R i).chart h p z) = w p (shift (f p ⟨i, n⟩) z)) :
    RealizesInput R T U F f i e where
  core j := k _ _ j
  tubeChart := by
    intro n h t l w o m p z hz
    obtain ⟨_, _, _, o', m', a⟩ := r n h
    obtain ⟨rfl, rfl⟩ := b.valid.only o.line o'.line m m'
    exact (a p z hz).trans
      (o'.unique b.toCompatibleCharts o p (((d.layout p) o.line).portData m hz))

include v

lemma configured :
    ∃ e, RealizesInput R T U F f i e := by
  choose t l w o m using fun n h => b.find v (n := n) h
  have k (p : P) (a : Interior (B i)) : ∃ c : Interior c,
      ((R i).Core p a → ∀ u : i ∈ U.used, c = embeddingAt U p u a) ∧
      ∀ n (h : n < (x i).count), ∀ z ∈ (x i).chartDomain (some n),
        (R i).chart h p z = a → c = w n h p (shift (f p ⟨i, n⟩) z) := by
    rcases (R i).split p a with r|⟨n,h,z,k,rfl⟩
    · have u := b.used.mpr ⟨v, (b.dom i).site r⟩
      exact ⟨embeddingAt U p u a, fun _ _ => rfl, fun n h z hz e => (r n h ⟨z, hz, e⟩).elim⟩
    refine ⟨w n h p (shift (f p ⟨i, n⟩) z), (fun r => (r n h ⟨_, k, rfl⟩).elim), ?_⟩
    intro n' h' z' k' e
    obtain ⟨rfl, rfl⟩ := (b.dom i).separate k k' e.symm
    rfl
  choose e h j using k
  exact ⟨e, from_one b d h (fun n h =>
    ⟨_, _, _, o n h, m n h, fun _ _ hz => j _ _ _ _ _ hz rfl⟩)⟩

variable (k : RealizesInput R T U F f i e)
include k

lemma near_core {p a} (r : (R i).Core p a) (u : i ∈ U.used) :
    uncurry e =ᶠ[𝓝 (p, a)] uncurry (fun q => embeddingAt U q u) := by
  have site := (b.dom i).site r
  filter_upwards [(b.dom i).disjointNearCore p a r] with ⟨q, y⟩ hy
  rcases (R i).split q y with r'|⟨n,h,z,hz,rfl⟩
  · exact k.core r' u
  obtain ⟨_, _, _, o, m⟩ := b.find v h
  refine (k.tubeChart h o m q hz).trans (Eq.trans (congrArg _ ?_) (o.inlet m h u q hz).symm)
  have pin : (x i).Pin n ((x i).outgoing n) := ⟨site, h, rfl⟩
  exact Prod.ext rfl ((((d.layout q) o.line).preservesHalfInterval _ m _ pin).fixes
    (pin.axialInterval ▸ hz.2) (hy n h z hz rfl))

lemma tubeChart_launched {n} (h : n < (x i).count) :
    SmoothAlong (Inner (B i).chamber) (Inner c.chamber) e
      ((fun y => (y.1, (R i).chart h y.1 y.2)) '' PortAction.cylinder P
          ((x i).chartDomain (some n))) ∧
    ∀ p z, z ∈ (x i).chartDomain (some n) →
      Manifold.Orientation.PreservesOrientationAt (B i).chamber.inside.orientation
        c.chamber.inside.orientation (e p)
        ((R i).chart h p z) ∧
      ∀ a, All R p a →
        ((R i).chart h).Straightens p
          (pullFrame (Inner (B i).chamber) (B := Inner c.chamber) (e p) (frame (evalAt U p a)))
            z := by
  obtain ⟨_, _, _, o, m⟩ := b.find v h
  have maps := fun p => (((d.layout p) o.line).portData m)
  obtain ⟨g, j⟩ := ((b.dom i).validTube h).laid (chartDomain_open ..) o.regular
    ((d.profilePlot ⟨i, n⟩).smoothAlong _ _) maps
    (fun p _ => k.tubeChart h o m p)
  exact ⟨g, fun p z hz => ⟨(j p z hz).1, fun _ r =>
    (j p z hz).2 _ (o.through r (maps p hz))⟩⟩

lemma smoothAlong :
    SmoothAlong (Inner (B i).chamber) (Inner c.chamber) e univ := by
  let s : Set (P × Interior (B i)) := {y | (R i).Core y.1 y.2}
  have g : SmoothAlong (Inner (B i).chamber) (Inner c.chamber) e s := by
    by_cases u : i ∈ U.used
    · exact ((SmoothAlong.of_place (loc_plot U u)).mono (subset_univ _)).congr
        (fun _ hy => (near_core b d v k hy u).symm)
    · exact .of_forall fun _ _ hy => (u (b.used.mpr ⟨v, (b.dom i).site hy⟩)).elim
  refine (g.union (SmoothAlong.iUnion (fun n : Fin (x i).count =>
    (tubeChart_launched b d v k n.isLt).1))).mono ?_
  rintro ⟨p, a⟩ -
  rcases (R i).split p a with h|⟨n,h,z,hz,rfl⟩
  · exact .inl h
  · exact Or.inr (mem_iUnion.mpr ⟨⟨n, h⟩, (p, z), hz, rfl⟩)

lemma positive (p) :
    Manifold.Orientation.PreservesOrientation (B i).chamber.inside.orientation
      c.chamber.inside.orientation (e p) := by
  have pos (a) :
      Manifold.Orientation.PreservesOrientationAt (B i).chamber.inside.orientation
        c.chamber.inside.orientation (e p) a := by
    rcases (R i).split p a with r|⟨n,h,z,hz,rfl⟩
    · have u := b.used.mpr ⟨v, (b.dom i).site r⟩
      exact ((U.placement p u).preservesOrientation.pointwise _).germ
        (ArcSubdivision.slice_eq (near_core b d v k r u)).symm
    · exact ((tubeChart_launched b d v k h).2 p z hz).1
  exact ⟨fun a => (pos a).regular, fun a => (pos a).preserves⟩

lemma read {p a} (r : All R p a) :
    pullFrame (Inner (B i).chamber) (B := Inner c.chamber) (e p) (frame (evalAt U p a)) =
      frame (a i) := by
  funext z
  rcases (R i).split p z with h|⟨n,h,z,hz,rfl⟩
  · have u := b.used.mpr ⟨v, (b.dom i).site h⟩
    exact (pullFrame_germ _ (ArcSubdivision.slice_eq (near_core b d v k h u))).trans
      (congrFun (loc_act U p u a) _)
  exact (((b.dom i).validTube h).detect hz (r i n h z hz)).mp
    (((tubeChart_launched b d v k h).2 p z hz).2 a r)

lemma on_tubeOverLine {p a z}
    (o : TubeOverLine R T U F t l w) (hz : z ∈ s.chartDomain t)
    (g : e p a = w p z) :
    ∃ (n : ℕ) (h : n < (x i).count), ⟨i, n⟩ ∈ l ∧
      ∃ y ∈ (x i).chartDomain (some n),
        a = (R i).chart h p y ∧ shift (f p ⟨i, n⟩) y = z := by
  rcases (R i).split p a with r|⟨n,h,y,hy,rfl⟩
  · have u := b.used.mpr ⟨v, (b.dom i).site r⟩
    rw [k.core r u] at g
    exact (o.avoid b.toCompatibleCharts u r ⟨z, hz, g.symm⟩).elim
  obtain ⟨_, _, _, o', m⟩ := b.find v h
  rw [k.tubeChart h o' m p hy] at g
  obtain ⟨rfl, rfl, g'⟩ :=
    o'.separate b.toCompatibleCharts o (((d.layout p) o'.line).portData m hy) hz g
  exact ⟨n, h, m, y, hy, rfl, g'⟩

omit d v in
lemma avoid {p a} (r : (R i).Core p a) (u : i ∈ U.used)
    (o : TubeOverLine R T U F t l w) :
    e p a ∉ w p '' s.chartDomain t := by
  rw [k.core r u]
  exact o.avoid b.toCompatibleCharts u r

lemma separate {i' : I} (v' : i' ∈ F.used)
    {e' : P → Interior (B i') → Interior c}
    (k' : RealizesInput R T U F f i' e') {p a a'}
    (g : e p a = e' p a') : i = i' ∧ a ≍ a' := by
  rcases (R i).split p a with r|⟨n,h,z,hz,rfl⟩
  · have u := b.used.mpr ⟨v, (b.dom i).site r⟩
    rcases (R i').split p a' with r'|⟨n,h,z,hz,rfl⟩
    · have u' := b.used.mpr ⟨v', (b.dom i').site r'⟩
      rw [k.core r u, k'.core r' u'] at g
      obtain rfl := loc_unique U g
      exact ⟨rfl, heq_of_eq (loc_inj U p u g)⟩
    · obtain ⟨_, _, _, o, m⟩ := b.find v' h
      rw [k'.tubeChart h o m p hz] at g
      exact (avoid b k r u o ⟨_, ((d.layout p) o.line).portData m hz, g.symm⟩).elim
  obtain ⟨_, _, _, o, m⟩ := b.find v h
  rw [k.tubeChart h o m p hz] at g
  have s := (d.layout p) o.line
  obtain ⟨n', _, m', z', hz', rfl, g'⟩ := on_tubeOverLine b d v' k' o (s.portData m hz) g.symm
  obtain ⟨eq, rfl⟩ := s.separate m' m hz' hz g'
  cases eq
  exact ⟨rfl, .refl _⟩

lemma exists_placement :
    ∃ e : P → Manifold.Collars.OrientedEmbedding (B i).chamber.inside c.chamber.inside,
      RealizesInput R T U F f i (fun p => (e p).f) ∧ Cylinder.PlacementPiecewiseSmooth e := by
  let j (p) : Manifold.Collars.OrientedEmbedding (B i).chamber.inside c.chamber.inside := {
    f := e p
    preservesOrientation := positive b d v k p
    inj := fun _ _ g => eq_of_heq (separate b d v k v k g).2
  }
  exact ⟨j, k, SmoothAlong.place (smoothAlong b d v k)⟩

end RealizesInput

namespace RealizesLayout

lemma from_seed (b : AdaptedCharts R T U F) (d : MovingLayout x s F f)
    (V : Operation B c) (cast : V.used = F.used)
    (t : ∀ i (v : i ∈ V.used), RealizesInput R T U F f i (fun p => embeddingAt V p v))
    (seed : ∀ p, ∃ a, All R p a ∧ evalAt V p a = evalAt U p a) :
    RealizesLayout R T U F f V where
  toAdaptedCharts := b
  movingLayout := d
  cast := cast
  realizesInput := t _
  act := by
    intro p a r
    obtain ⟨a', r', e⟩ := seed p
    apply bareTangle_ext
    funext y
    by_cases h : Off V p y
    · refine (off_eq V h a a').trans ?_
      rw [e]
      by_contra diff
      obtain ⟨i, u, x, k, j⟩ := b.differ r' r diff
      have v : i ∈ V.used := cast ▸ (b.used.mp u).1
      exact h i v ⟨x, ((t i v).core k u).trans j⟩
    unfold Off at h
    push Not at h
    obtain ⟨i, v, x, rfl⟩ := h
    exact (place_here (V.placement p v) x).cancel.mp (congrFun
      ((loc_act V p v a).trans (RealizesInput.read b d (cast ▸ v) (t i v) r).symm) x)

lemma exists_realizesLayout [Finite I] (b : AdaptedCharts R T U F) (d : MovingLayout x s F f) :
    ∃ V, RealizesLayout R T U F f V := by
  choose e t pp using fun i : F.used =>
    RealizesInput.exists_placement b d i.prop (RealizesInput.configured b d i.prop).choose_spec
  obtain ⟨a, r⟩ := PortCharts.all_sample b.dom
  let S (p) : InsertionSample (fun i : F.used => (B i).signature p) (c.signature p) := {
    placements := fun i => e i p
    disjoint_ranges := fun {i j} n => disjoint_left.mpr (by
      rintro _ ⟨_, rfl⟩ ⟨_, g⟩
      exact n (Subtype.ext (RealizesInput.separate b d i.prop (t i) j.prop (t j) g.symm).1))
    inputs := fun i => (a i).get p
    output := evalAt U p (fun i => (a i).get p)
    frame := fun i => RealizesInput.read b d i.prop (t i) (r p)
  }
  let V : Operation B c := ⟨F.used, SpatialAlgebra.plainOperationFamily (fun p => (S p).insertion)
    (InsertionSample.plot pp (fun i => (a i).pp) (U.evaluate a).pp)⟩
  exact ⟨V, from_seed b d V rfl (fun i v => t ⟨i, v⟩)
    (fun p => ⟨_, r p, (S p).insert_inputs⟩)⟩

end RealizesLayout

def AgreesOnUsed (x : I → PortShape) (F : Wiring I) (f g : ProfileAssignment I) :=
  ∀ a, F.ValidPort x a → EqOn (f a) (g a) (a.chamber x)

namespace RealizesLayout

variable {V : Operation B c}
    (r : RealizesLayout R T U F f V) {g : P → ProfileAssignment I}
include r

lemma eq_iff {W} (r' : RealizesLayout R T U F g W) :
    V = W ↔ ∀ p, AgreesOnUsed x F (f p) (g p) := by
  constructor
  · rintro rfl p ⟨i, n⟩ ⟨u, h⟩ t ht
    have v : i ∈ V.used := r.cast.symm ▸ u
    obtain ⟨_, _, _, o, m⟩ := r.find u h
    have z : (0, t) ∈ (x i).chartDomain (some n) := ⟨disc_zero, ht⟩
    exact congrArg Prod.snd (o.separate r.toCompatibleCharts o
      (((r.movingLayout.layout p) o.line).portData m z)
      (((r'.movingLayout.layout p) o.line).portData m z)
      (((r.realizesInput v).tubeChart h o m p z).symm.trans
        ((r'.realizesInput v).tubeChart h o m p z))).2.2
  intro e
  refine loc_ext (r.cast.trans r'.cast.symm) ?_ ?_
  · intro p
    obtain ⟨a, h⟩ := PortCharts.all_sample r.dom
    exact ⟨_, (r.act (h p)).trans (r'.act (h p)).symm⟩
  intro p i v v'
  have u : i ∈ F.used := r.cast ▸ v
  funext y
  rcases (R i).split p y with k|⟨n,h,z,hz,rfl⟩
  · have site := r.used.mpr ⟨u, (r.dom i).site k⟩
    exact ((r.realizesInput v).core k site).trans ((r'.realizesInput v').core k site).symm
  obtain ⟨_, _, _, o, m⟩ := r.find u h
  rw [(r.realizesInput v).tubeChart h o m p hz, (r'.realizesInput v').tubeChart h o m p hz]
  exact congrArg _ (Prod.ext rfl (e p ⟨i, n⟩ ⟨u, h⟩ hz.2))

lemma pull (j : Q ⟶ P) :
    RealizesLayout (fun i => (R i).pull j) (T.pull j) (U.pull j) F
      (fun q => f (j q)) (V.pull j) where
  toAdaptedCharts := r.toAdaptedCharts.pull j
  movingLayout := r.movingLayout.pull j
  cast := r.cast
  act h := r.act h
  realizesInput := by
    intro i v
    refine RealizesInput.from_one (r.toAdaptedCharts.pull j) (r.movingLayout.pull j)
      (fun _ _ k => (r.realizesInput v).core k) ?_
    intro n h
    obtain ⟨_, _, _, o, m⟩ := r.find (r.cast ▸ show i ∈ V.used from v) h
    exact ⟨_, _, _, o.pull j, m, fun q _ => (r.realizesInput v).tubeChart h o m (j q)⟩

end RealizesLayout

lemma AdaptedCharts.realizesLayout_plain (b : AdaptedCharts R T U F)
    (site : ∀ i ∈ F.used, x i ≠ strand) :
    RealizesLayout R T U F (fun _ _ => .refl) U where
  toAdaptedCharts := b
  movingLayout := .const (.bare b.valid site)
  cast := Set.ext fun _ => b.used.trans
    ⟨And.left, fun h => ⟨h, site _ h⟩⟩
  act _ := rfl
  realizesInput v := {
    core := fun _ _ => rfl
    tubeChart := fun h _ _ _ o m p _ hz => o.inlet m h v p hz
  }

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
