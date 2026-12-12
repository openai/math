import OAI.Geometry.Skein.WeightedSamples
import OAI.Geometry.Skein.WeightedTangle.ChartTransitions
import OAI.Geometry.Skein.WeightedTangle.PortAction.OrderedProfiles

/-!
Smooth families of tube charts straighten the parameter projection and control the motion of port
layouts.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open OAI.Topology.AffinePlot

variable {l m n : ℕ} {A : OpenManifold l} {B : OpenManifold m} {C : OpenManifold n}

/-- Piecewise smoothly, with common subdivision. -/
def SmoothAlong (A : OpenManifold l) (B : OpenManifold m)
    (f : P → A.X → B.X) (u : Set (P × A.X)) : Prop :=
  ∀ᶠ s in cover P.s, ∀ z ∈ u, PlotAt.patch f z s

namespace SmoothAlong

variable {f h : P → A.X → B.X} {u : Set (P × A.X)} {p : P} {x : A.X}

lemma germ (d : SmoothAlong A B f u) {z} (hz : z ∈ u) : PlotAt A B f z.1 z.2 :=
  d.mono fun _ k => k z hz

lemma compact (k : IsCompact u) (d : ∀ z ∈ u, PlotAt A B f z.1 z.2) :
    SmoothAlong A B f u := PlotAt.assembled k d

lemma const {g : A.X → B.X} (k : ∀ z ∈ u, SmoothAt A B g z.2) :
    SmoothAlong A B (fun _ => g) u :=
  .of_forall fun _ z hz _ =>
    ⟨_, (k z hz).comp smoothAt_snd, .of_forall fun _ _ => rfl⟩

lemma congr (d : SmoothAlong A B f u)
    (k : ∀ z ∈ u, uncurry f =ᶠ[𝓝 z] uncurry h) : SmoothAlong A B h u := by
  filter_upwards [d] with s hs z hz hp
  obtain ⟨g, sg, e⟩ := hs z hz hp
  exact ⟨g, sg, (e.and (k z hz)).mono fun _ ey i => (ey.1 i).trans ey.2⟩

lemma mono (d : SmoothAlong A B f u) {w} (e : w ⊆ u) :
    SmoothAlong A B f w :=
  Filter.Eventually.mono d fun _ k z hz => k z (e hz)

lemma union (d : SmoothAlong A B f u) {w} (k : SmoothAlong A B f w) :
    SmoothAlong A B f (u ∪ w) := by
  filter_upwards [d, k] with s a b z hz
  exact Or.elim hz (a z) (b z)

lemma iUnion {κ : Sort*} [Finite κ] {v : κ → Set (P × A.X)}
    (d : ∀ i, SmoothAlong A B f (v i)) :
    SmoothAlong A B f (⋃ i, v i) := by
  filter_upwards [eventually_all.mpr d] with s a z hz
  obtain ⟨i, k⟩ := mem_iUnion.mp hz
  exact a i z k

lemma pair (d : SmoothAlong A B f u) {g : P → A.X → C.X}
    (k : SmoothAlong A C g u) :
    SmoothAlong A (B.prod C) (fun p x => (f p x, g p x)) u := by
  filter_upwards [d, k] with s a b z hz hp
  obtain ⟨_, sg, e⟩ := a z hz hp
  obtain ⟨_, sh, j⟩ := b z hz hp
  exact ⟨_, sg.pair sh, (e.and j).mono fun _ r i => Prod.ext (r.1 i) (r.2 i)⟩

lemma reindex (d : SmoothAlong A B f u) (j : Q ⟶ P)
    {w} (e : ∀ z ∈ w, (j z.1, z.2) ∈ u) :
    SmoothAlong A B (fun q => f (j q)) w := by
  filter_upwards [(Topology.Prism.piecewiseLinear j).base_change d] with s hs z hz hp
  obtain ⟨t, a, k, i, r⟩ := hs
  obtain ⟨g, sg, hg⟩ := k _ (e z hz) (i ⟨_, hp⟩)
  have eq : (j z.1).val = a z.1 := r ⟨_, hp⟩
  change SmoothAt ((vec P.E).prod A) B g ((j z.1).val, z.2) at sg
  rw [eq] at sg
  refine ⟨_, PlotAt.post ((PlotAt.post smoothAt_fst (smoothAt_affine a z.1)).pair smoothAt_snd) sg,
      ?_⟩
  filter_upwards [(prism_left j z.2).eventually hg] with y hy ym
  have ey : (j y.1).val = a y.1 := r ⟨_, ym⟩
  change g (a _, _) = _
  rw [← ey]
  exact hy (i ⟨_, ym⟩)

variable {g : P → B.X → C.X} {v : Set (P × B.X)}

lemma trans (d : SmoothAlong A B f u) (k : SmoothAlong B C g v)
    (e : ∀ z ∈ u, (z.1, f z.1 z.2) ∈ v) :
    SmoothAlong A C (fun p => g p ∘ f p) u := by
  filter_upwards [d, k] with s a b z hz hp
  obtain ⟨i, si, r⟩ := a z hz hp
  obtain ⟨j, sj, t⟩ := b _ (e z hz) hp
  change SmoothAt ((vec P.E).prod B) C j (z.1.val, f z.1 z.2) at sj
  rw [← r.self_of_nhds hp] at sj
  refine ⟨_, PlotAt.post (smoothAt_fst.pair si) sj, ?_⟩
  filter_upwards [r, (d.germ hz).tendsto_graph.eventually t] with y ry ty h
  simp only [comp_apply, ry h]
  exact ty h

lemma peel (d : SmoothAlong A B f u) (r : ∀ z ∈ u, LocalDiffeoAt A B (f z.1) z.2)
    (k : SmoothAlong A C (fun p => g p ∘ f p) u) :
    SmoothAlong B C g ((fun z => (z.1, f z.1 z.2)) '' u) := by
  filter_upwards [d, k] with s a b
  rintro _ ⟨⟨p, x⟩, hx, rfl⟩ hp
  obtain ⟨i, si, u⟩ := a _ hx hp
  obtain ⟨j, sj, t⟩ := b _ hx hp
  have H := si.localDiffeoAt_over ((r _ hx).congr
    (((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually u).mono
      fun _ k => (k hp).symm))
  refine ⟨j ∘ H.inv, ?_, (d.germ hx).lift (r _ hx) ?_⟩
  · have sl := sj
    have e : H.inv ((«over» i) (p.val, x)) = (p.val, x) := H.left.self_of_nhds
    change SmoothAt ((vec P.E).prod A) C j (p.val, x) at sl
    rw [← e] at sl
    change SmoothAt ((vec P.E).prod B) C _ (p.val, f p x)
    have t : i (p.val, x) = f p x := u.self_of_nhds hp
    rw [← t]
    exact sl.comp H.localDiffeoAt_inv.smoothAt
  · filter_upwards [u, t, (PlotAt.pv (A := A)).eventually H.left] with z a b c e
    change j (H.inv (z.1.val, f z.1 z.2)) = g z.1 (f z.1 z.2)
    refine Eq.trans ?_ (b e)
    rw [← a e]
    exact congrArg _ c

open Cylinder
variable {X Y : Manifold.Collars.OrientedManifold n}
  {a : P → Manifold.Collars.OrientedEmbedding X Y}

lemma of_place (d : PlacementPiecewiseSmooth a) :
    SmoothAlong X.toOpenManifold Y.toOpenManifold (fun p => (a p).f) univ := by
  filter_upwards [plotFilter_iff.mp d] with t ht z _ hp
  obtain ⟨ρ, e⟩ := exists_retract t.cell.nonempty
  obtain ⟨g, sg, hg⟩ := ht _ (plotFilter_std e) (z.1.val, z.2) hp
  refine ⟨_, sg, ?_⟩
  filter_upwards [(PlotAt.pv (A := X.toOpenManifold)).eventually <|
    eventually_nhdsWithin_iff.mp hg] with y hy k
  specialize hy k
  change _ = (a (t.i _)).f _ at hy
  rw [fixPiece t e y.1 k] at hy
  exact hy

lemma place (d : SmoothAlong X.toOpenManifold Y.toOpenManifold (fun p => (a p).f) univ) :
    PlacementPiecewiseSmooth a := by
  apply plotFilter_iff.mpr
  filter_upwards [d] with t ht p hp
  obtain ⟨ρ, hρ, r, hr, e⟩ := hp.factor
  rw [e]
  refine PlacementFamily.reparam (f := fun x => a (t.i (ρ x))) ?_ hr
  intro z hz
  let q : P := t.i ⟨z.1, hz⟩
  exact (ht (q, z.2) trivial).smoothGermOn hz ρ hρ

end SmoothAlong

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

open ArcSubdivision (ambientOrientation transverseOrientation axisPoint)

lemma prism_compact (P : Topology.Prism) : IsCompact (univ : Set P) :=
  isCompact_iff_compactSpace.mp P.cell.compact |>.isCompact_univ

abbrev disc : Set Plane := Metric.ball 0 1

abbrev tube (w : Set ℝ) : Set PortCoordinates := disc ×ˢ w

/-- All parameters, fiberwise domain. -/
abbrev cylinder (P : Topology.Prism) {X : Type} (v : Set X) : Set (P × X) :=
  Prod.snd ⁻¹' v

lemma zone_compact {X : Type} [TopologicalSpace X] {v : Set X} (k : IsCompact v) :
    IsCompact (PortAction.cylinder P v) := by
  rw [show PortAction.cylinder P v = univ ×ˢ v from Set.ext fun _ =>
    ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩]
  exact (prism_compact P).prod k

abbrev PortShape.chartDomain (s : PortShape) (t) := tube (s.axialInterval t)

lemma tube_mono {w u : Set ℝ} (e : w ⊆ u) : tube w ⊆ tube u :=
  prod_mono_right e

lemma axialInterval_open (s : PortShape) (t) : IsOpen (s.axialInterval t) := by
  cases t
  · exact isOpen_Ioo
  simp only [PortShape.axialInterval, halfInterval]
  split_ifs <;> apply isOpen_Ioo

lemma chartDomain_open (s : PortShape) (t) : IsOpen (s.chartDomain t) :=
  Metric.isOpen_ball.prod (axialInterval_open s t)

lemma disc_zero : (0 : Plane) ∈ disc := Metric.mem_ball_self one_pos

lemma chartDomain_flip {s : PortShape} {t z} :
    inversion z ∈ s.mirror.chartDomain t ↔ z ∈ s.chartDomain t :=
  and_congr Iff.rfl (axialInterval_neg s t z.2)

def shift (f : Manifold.Collars.IncreasingDiffeo) (z : PortCoordinates) :
    PortCoordinates := (z.1, f z.2)

lemma shift_flip (f : Manifold.Collars.IncreasingDiffeo) (z : PortCoordinates) :
    shift f.mirror (inversion z) = inversion (shift f z) :=
  Prod.ext rfl (congrArg (fun t => -f t) (neg_neg z.2))

lemma shift_inj (f : Manifold.Collars.IncreasingDiffeo) : Injective (shift f) :=
  fun _ _ e =>
    have h := congrArg Prod.fst e
    Prod.ext h (f.inj (congrArg Prod.snd e))

lemma inversion_sq : Involutive inversion := fun _ => Prod.ext rfl (neg_neg _)

lemma shift_pos (f : Manifold.Collars.IncreasingDiffeo) :
    Manifold.Orientation.PreservesOrientation ambientOrientation ambientOrientation (shift f) :=
  (Manifold.Orientation.PreservesOrientation.identity transverseOrientation).prod f.positive

lemma inversion_neg :
    Manifold.Orientation.PreservesOrientation ambientOrientation ambientOrientation.neg
      inversion := by
  have h := (Manifold.Orientation.PreservesOrientation.identity transverseOrientation).prod
    (Manifold.Orientation.negative_real (f := fun x => -x) (by fun_prop) (fun _ => by simp))
  rw [Manifold.Orientation.rightFirst_neg_right] at h
  exact h

lemma axis_fixed {f : PortCoordinates → PortCoordinates} {z}
    (e : Prod.fst ∘ f = Prod.fst) (h : SmoothAt PortSpace PortSpace f z) :
    pullFrame PortSpace (B := PortSpace) f axis z = axis z := by
  rcases z with ⟨y, t⟩
  by_cases k : y = 0
  · subst y
    apply (ArcSubdivision.preservesTransverseFrame_back h).mp
    exact ⟨congrFun e _, congrArg (fun g => derivAt PortSpace _ g (0, t)) e⟩
  have m : (f (y, t)).1 ≠ 0 := (congrFun e (y, t)).trans_ne k
  rw [pullFrame, not_not.mp (mt ArcSubdivision.axis_support.mp m),
    not_not.mp (mt (ArcSubdivision.axis_support (z := (y, t))).mp k)]
  rfl

lemma axis_shift (f : Manifold.Collars.IncreasingDiffeo) :
    pullFrame PortSpace (B := PortSpace) (shift f) axis = axis :=
  funext fun z => axis_fixed rfl (LocalDiffeoAt.smoothAt ((shift_pos f).regular z))

lemma axis_flip : pullFrame PortSpace (B := PortSpace) inversion axis = axis :=
  funext fun z => axis_fixed rfl (inversion_here z).smoothAt

section

variable {x : I → PortShape} {f : ProfileAssignment I} {w : Set ℝ} {l : List (InputPort I)}
  {a b : InputPort I}

lemma OrderedProfiles.portData (r : OrderedProfiles x f w l) (ha : a ∈ l) :
    MapsTo (shift (f a)) (tube (a.chamber x)) (tube w) :=
  fun _ k => ⟨k.1, r.inside a ha k.2⟩

private lemma pairwise_or {κ : Type} {r : κ → κ → Prop} {l : List κ} (h : l.Pairwise r)
    {a b} (ha : a ∈ l) (hb : b ∈ l) (n : a ≠ b) : r a b ∨ r b a := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    obtain ⟨k, h⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl|ha'
    · exact .inl (k b ((List.mem_cons.mp hb).resolve_left (Ne.symm n)))
    rcases List.mem_cons.mp hb with rfl|hb
    · exact .inr (k a ha')
    exact ih h ha' hb

lemma OrderedProfiles.separate (r : OrderedProfiles x f w l)
    (ha : a ∈ l) (hb : b ∈ l) {z z'} (hz : z ∈ tube (a.chamber x))
    (hz' : z' ∈ tube (b.chamber x))
    (e : shift (f a) z = shift (f b) z') :
    a = b ∧ z = z' := by
  have ab : a = b := by
    by_contra ne
    rcases pairwise_or r.queue ha hb ne with h|h
    · exact (h _ hz.2 _ hz'.2).ne (congrArg Prod.snd e)
    · exact (h _ hz'.2 _ hz.2).ne (congrArg Prod.snd e.symm)
  subst b
  exact ⟨rfl, shift_inj _ e⟩

end

def ProfilePlot (f : P → Manifold.Collars.IncreasingDiffeo) :=
  ∀ (p : P) (t : ℝ), PlotAt LineM LineM (fun q => (f q).fn) p t

namespace ProfilePlot

variable {f g : P → Manifold.Collars.IncreasingDiffeo}

lemma const (f : Manifold.Collars.IncreasingDiffeo) : ProfilePlot (fun _ : P => f) :=
  fun _ _ => PlotAt.const (LocalDiffeoAt.smoothAt (f.positive.regular _))

lemma pull (h : ProfilePlot f) (j : Q ⟶ P) :
    ProfilePlot (fun q => f (j q)) :=
  fun _ _ => PlotAt.reindex j (h _ _)

lemma trans (h : ProfilePlot f) (k : ProfilePlot g) :
    ProfilePlot (fun p => (f p).trans (g p)) :=
  fun p t => (k p _).comp (h p t)

lemma mirror (h : ProfilePlot f) : ProfilePlot (fun p => (f p).mirror) := by
  have a : ∀ p : P, ∀ t : ℝ, PlotAt LineM LineM (fun _ t => - (t : ℝ)) p t :=
    fun _ _ => PlotAt.const (LocalDiffeoAt.smoothAt ((Manifold.Orientation.negative_real (f := fun x => -x)
      (by fun_prop) (fun _ => by simp)).regular _))
  exact fun p t => (a p _).comp ((h p _).comp (a p t))

lemma blend (h : ProfilePlot f) (k : ProfilePlot g)
    {s : P → ℝ} (hs : PlotScalar s) (b : ∀ p, s p ∈ Icc (0 : ℝ) 1) :
    ProfilePlot (fun p => (f p).blend (g p) (s p) (b p)) := by
  intro p t
  have a := PlotVal.use (p := p) (B := LineM) (x := t) hs
  exact (((PlotAt.fixed (B := LineM) (1 : ℝ)).sub a).mul (h p t)).add (a.mul (k p t))

lemma smoothAlong (h : ProfilePlot f) (s : PortShape) (t) :
    SmoothAlong PortSpace PortSpace (fun p => shift (f p)) (PortAction.cylinder P
        (s.chartDomain t)) := by
  have g : SmoothAlong LineM LineM (fun p => (f p).fn) (PortAction.cylinder P (Icc (-1 : ℝ) 1)) :=
    .compact (zone_compact isCompact_Icc) (fun _ _ => h _ _)
  exact (SmoothAlong.const (fun _ _ => smoothAt_fst)).pair
    ((SmoothAlong.const (fun _ _ => smoothAt_snd)).trans g (fun _ z =>
      Ioo_subset_Icc_self (axialInterval_fullInterval s t z.2)))

end ProfilePlot

structure MovingLayout (x : I → PortShape) (s : PortShape)
    (F : Wiring I) (f : P → ProfileAssignment I) : Prop where
  layout (p) : Layout x s F (f p)
  profilePlot (a) : ProfilePlot (fun p => f p a)

namespace MovingLayout
variable {J : Type} {x : I → PortShape} {y : J → PortShape}
    {s : PortShape} {F : Wiring I} {f g : P → ProfileAssignment I}

lemma const {f : ProfileAssignment I} (h : Layout x s F f) :
    MovingLayout x s F (fun _ : P => f) :=
  ⟨fun _ => h, fun _ => .const _⟩

lemma pull (h : MovingLayout x s F f) (j : Q ⟶ P) :
    MovingLayout x s F (fun q => f (j q)) :=
  ⟨fun _ => h.layout _, fun a => (h.profilePlot a).pull j⟩

lemma blend (h : MovingLayout x s F f) (k : MovingLayout x s F g)
    {r : P → ℝ} (hs : PlotScalar r) (b : ∀ p, r p ∈ Icc (0 : ℝ) 1) :
    MovingLayout x s F (fun p a => (f p a).blend (g p a) (r p) (b p)) :=
  ⟨fun p => Layout.blend (b p) (h.layout p) (k.layout p),
    fun a => (h.profilePlot a).blend (k.profilePlot a) hs b⟩

lemma mirror (h : MovingLayout x s F f) :
    MovingLayout (fun i => (x i).mirror) s.mirror F.mirror
      (fun p a => (f p a).mirror) :=
  ⟨fun p => (h.layout p).reflect, fun a => (h.profilePlot a).mirror⟩

lemma focus {r : I → J} {g : P → ProfileAssignment J}
    (h : MovingLayout y s (F.map r) g) :
    MovingLayout (fun i => y (r i)) s F (fun p a => g p (a.map r)) :=
  ⟨fun p => (h.layout p).focus, fun _ => h.profilePlot _⟩

lemma stitch (h : MovingLayout x s F f) {G : I → Wiring J} {g : I → P → ProfileAssignment J}
    (k : ∀ i, MovingLayout y (x i) (G i) (g i)) (v : ∀ i, (G i).Valid y (x i))
    (C : SubstitutionAdapter G) :
    MovingLayout y s (F.sub G) (fun p => C.stitch (f p) (fun i => g i p)) where
  layout p := (h.layout p).stitch (fun i => (k i).layout p) v C
  profilePlot a := by
    unfold SubstitutionAdapter.stitch
    rcases C.atInputPort a with _|⟨i,_|t⟩
    · exact .const _
    · exact (k i).profilePlot a
    · exact ((k i).profilePlot a).trans (h.profilePlot _)

end MovingLayout

abbrev TubeChart (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2) :=
  P → PortCoordinates → M.inside.X

namespace TubeChart

variable {w : TubeChart P M} {v : TubeChart P N} {s t : Set PortCoordinates}

structure Regular (w : TubeChart P M) (s : Set PortCoordinates) : Prop where
  smoothAlong : SmoothAlong PortSpace (Inner M) w (PortAction.cylinder P s)
  pos p : ∀ ⦃z⦄, z ∈ s → Manifold.Orientation.PreservesOrientationAt ambientOrientation M.inside.orientation (w p) z

lemma Regular.localDiffeoAt (h : w.Regular s) (p) {z} (hz : z ∈ s) :
    LocalDiffeoAt PortSpace (Inner M) (w p) z := (h.pos p hz).regular

lemma Regular.pull (h : w.Regular s) (j : Q ⟶ P) :
    TubeChart.Regular (M := M) (fun q => w (j q)) s :=
  ⟨h.smoothAlong.reindex j (fun _ k => k), fun _ => h.pos _⟩

lemma Regular.push (h : w.Regular s) {f : P → Manifold.Collars.OrientedEmbedding M.inside N.inside}
    (hf : Cylinder.PlacementPiecewiseSmooth f) :
    TubeChart.Regular (M := N) (fun p => (f p).f ∘ w p) s :=
  ⟨h.smoothAlong.trans (.of_place hf) (fun _ _ => trivial),
    fun p _ hz => (h.pos p hz).comp ((f p).preservesOrientation.pointwise _)⟩

lemma Regular.minus (h : w.Regular s) (e : MapsTo inversion t s) :
    TubeChart.Regular (M := M.neg) (fun p => w p ∘ inversion) t :=
  ⟨(SmoothAlong.const (fun _ _ => (inversion_here _).smoothAt)).trans h.smoothAlong
      (fun _ hz => e hz),
    fun p _ hz => (inversion_neg.pointwise _).comp (h.pos p (e hz)).neg⟩

def Straightens (w : TubeChart P M) (p : P) (a : FrameField M) (z : PortCoordinates) :=
  pullFrame PortSpace (B := Inner M) (w p) a z = axis z

lemma Regular.detect (h : w.Regular s) {p} {a b : FrameField M} {z} (hz : z ∈ s)
    (u : w.Straightens p a z) :
    w.Straightens p b z ↔ b (w p z) = a (w p z) := by
  unfold Straightens
  rw [← u, (h.localDiffeoAt p hz).cancel]

/-- Through compatibility in a window square. -/
lemma Regular.straightens_parameterProjection (h : w.Regular s) {p} {z} (hz : z ∈ s)
    (f : M.inside.X → N.inside.X) (b : FrameField N)
    (d : SmoothAt (Inner M) (Inner N) f (w p z))
    {g : PortCoordinates → PortCoordinates} (k : LocalDiffeoAt PortSpace PortSpace g z)
    (ax : pullFrame PortSpace (B := PortSpace) g axis z = axis z)
    (j : v.Regular t) (gt : g z ∈ t)
    (e : f ∘ w p =ᶠ[𝓝 z] v p ∘ g) :
    w.Straightens p (pullFrame (Inner M) (B := Inner N) f b) z ↔ v.Straightens p b (g z) := by
  unfold Straightens
  rw [(h.localDiffeoAt p hz).smoothAt.pullFrame_comp d, pullFrame_germ b e,
    ← k.smoothAt.pullFrame_comp (j.localDiffeoAt p gt).smoothAt, ← ax, k.cancel]

lemma Regular.straightens_map (h : w.Regular s) {p} {z} (hz : z ∈ s)
    (f : Manifold.Collars.OrientedEmbedding M.inside N.inside) (b : FrameField N)
    (e : f.f ∘ w p =ᶠ[𝓝 z] v p) :
    w.Straightens p (pullFrame (Inner M) (B := Inner N) f.f b) z ↔ v.Straightens p b z := by
  unfold Straightens
  rw [(h.localDiffeoAt p hz).smoothAt.pullFrame_comp (LocalDiffeoAt.smoothAt
        (f.preservesOrientation.regular _)), pullFrame_germ b e]

lemma Regular.laid (h : w.Regular s) (o : IsOpen s) (j : v.Regular t)
    {a : P → Manifold.Collars.IncreasingDiffeo} (d : SmoothAlong PortSpace PortSpace
        (fun p => shift (a p)) (PortAction.cylinder P s))
    (m : ∀ p, MapsTo (shift (a p)) s t)
    {f : P → M.inside.X → N.inside.X}
    (e : ∀ p z, z ∈ s → f p (w p z) = v p (shift (a p) z)) :
    SmoothAlong (Inner M) (Inner N) f ((fun z => (z.1, w z.1 z.2)) '' PortAction.cylinder P s) ∧
    ∀ p z, z ∈ s →
      Manifold.Orientation.PreservesOrientationAt M.inside.orientation N.inside.orientation (f p)
        (w p z) ∧
      ∀ b, v.Straightens p b (shift (a p) z) →
        w.Straightens p (pullFrame (Inner M) (B := Inner N) (f p) b) z := by
  constructor
  · apply h.smoothAlong.peel (fun _ hz => h.localDiffeoAt _ hz)
    apply (d.trans j.smoothAlong (fun _ hz => m _ hz)).congr
    intro z hz
    filter_upwards [(o.preimage continuous_snd).mem_nhds hz] with _ k
    exact (e _ _ k).symm
  intro p z hz
  have k := (shift_pos (a p)).pointwise z
  have l : f p ∘ w p =ᶠ[𝓝 z] v p ∘ shift (a p) := by
    filter_upwards [o.mem_nhds hz] with _ y
    exact e _ _ y
  have u := (h.pos p hz).of_comp_right ((k.comp (j.pos p (m p hz))).germ l.symm)
  exact ⟨u, fun b => (h.straightens_parameterProjection hz (f p) b
        (LocalDiffeoAt.smoothAt u.regular)
    k.regular (congrFun (axis_shift _) _) j (m p hz) l).mpr⟩

end TubeChart

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
