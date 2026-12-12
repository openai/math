import OAI.Geometry.Skein.SeparatingCut.NormalDirections

/-!
A phase agrees locally with the unit normal up to a continuous circle-valued factor. Splitting the
transition cocycle glues these local phases on a region.
-/

/-!
## Lift condition

Our lifts use functions with values on **all** of the exterior, including on the sheet.
-/

namespace OAI.Geometry.Skein.SeparatingCut.Phases

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {d : ℕ} {p : FramedSubmanifold E M d} {R : Set M} {x : M} {n : M → Euclidean 2}
variable {u v : M → Circle}

structure PhaseAt (p : FramedSubmanifold E M d) (R : Set M) (u : M → Circle) (x : M) : Prop where
  off : x ∉ p.support → ContinuousWithinAt u R x
  on_sheet : x ∈ p.support → ∀ ⦃n⦄, Normal p x n → ContinuousWithinAt (u / (unitDirection ∘ n)) R x

def PhaseOn (p : FramedSubmanifold E M d) (R : Set M) (u : M → Circle) : Prop :=
  ∀ ⦃x⦄, x ∈ R → PhaseAt p R u x

namespace PhaseAt

lemma bare (b : x ∉ p.support) (h : ContinuousWithinAt u R x) :
    PhaseAt p R u x :=
  ⟨fun _ => h, fun a => (b a).elim⟩

lemma carried (b : x ∈ p.support)
    (g : Normal p x n) (h : ContinuousWithinAt (u / (unitDirection ∘ n)) R x) :
    PhaseAt p R u x := by
  refine ⟨fun a => (a b).elim, fun _ m f => ?_⟩
  have t := h.mul (ambient_ratio b g f R)
  rwa [div_mul_div_cancel] at t

variable {P : Set M}

lemma nearer (h : PhaseAt p R u x) (a : R ∈ 𝓝[P] x) : PhaseAt p P u x where
  off b := (h.off b).mono_of_mem_nhdsWithin a
  on_sheet b _ g := (h.on_sheet b g).mono_of_mem_nhdsWithin a

lemma union (h : PhaseAt p R u x) (k : PhaseAt p P u x) :
    PhaseAt p (R ∪ P) u x where
  off b := (h.off b).union (k.off b)
  on_sheet b _ g := (h.on_sheet b g).union (k.on_sheet b g)

lemma vacuous (e : 𝓝[R] x = ⊥) : PhaseAt p R u x where
  off _ := by simp [ContinuousWithinAt,e]
  on_sheet _ _ _ := by simp [ContinuousWithinAt,e]

lemma twist (h : PhaseAt p R u x) (g : ContinuousWithinAt v R x) : PhaseAt p R (v*u) x where
  off b := g.mul (h.off b)
  on_sheet b _ i := by rw [mul_div_assoc]; exact g.mul (h.on_sheet b i)

lemma ratio (h : PhaseAt p R u x) (g : PhaseAt p R v x) :
    ContinuousWithinAt (u/v) R x := by
  by_cases b : x ∈ p.support
  · obtain ⟨m, i⟩ := some_normal b
    have t := (h.on_sheet b i).div' (g.on_sheet b i)
    rwa [div_div_div_cancel_right] at t
  exact (h.off b).div' (g.off b)

lemma congr (h : PhaseAt p R u x) (a : x ∈ R) (e : v =ᶠ[𝓝[R] x] u) : PhaseAt p R v x where
  off b := (h.off b).congr_of_eventuallyEq e (by exact mem_of_mem_nhdsWithin (s := R) a e)
  on_sheet b m g := by
    have e' : (v / (unitDirection ∘ m)) =ᶠ[𝓝[R] x] (u / (unitDirection ∘ m)) :=
      e.div (EventuallyEq.rfl)
    exact (h.on_sheet b g).congr_of_eventuallyEq e' (by exact mem_of_mem_nhdsWithin (s := R) a e')

end PhaseAt

namespace PhaseOn
variable {P : Set M}

lemma mono (h : PhaseOn p R u) (s : P ⊆ R) : PhaseOn p P u :=
  fun _ a => (h (s a)).nearer (mem_of_superset self_mem_nhdsWithin s)

lemma union (h : PhaseOn p R u) (g : PhaseOn p P u) (a : IsClosed R) (b : IsClosed P) :
    PhaseOn p (R ∪ P) u := by
  have atx {Q : Set M} (w : PhaseOn p Q u) (c : IsClosed Q) (y : M) : PhaseAt p Q u y := by
    by_cases e : y ∈ Q
    · exact w e
    exact PhaseAt.vacuous (Filter.not_neBot.mp fun j =>
      e (c.closure_subset (mem_closure_iff_nhdsWithin_neBot.mpr j)))
  exact fun y _ => (atx h a y).union (atx g b y)

lemma twist (h : PhaseOn p R u) (g : ContinuousOn v R) : PhaseOn p R (v*u) :=
  fun _ a => (h a).twist (g _ a)

lemma ratio (h : PhaseOn p R u) (g : PhaseOn p R v) :
    ContinuousOn (u/v) R :=
  fun _ a => (h a).ratio (g a)

lemma congr (h : PhaseOn p R u) (e : EqOn u v R) : PhaseOn p R v :=
  fun _ a => (h a).congr a (e.symm.eventuallyEq_of_mem self_mem_nhdsWithin)

lemma change {q : FramedSubmanifold E M d} (h : PhaseOn p R u)
    (s : NormalCompatible q R) (e : EqOn p.frame q.frame R) : PhaseOn q R u := by
  intro y a
  have i : y ∈ p.support ↔ y ∈ q.support := by
    rw [← p.frame_ne, e a, q.frame_ne]
  refine ⟨fun b => (h a).off (mt i.mp b), fun b m f => ?_⟩
  obtain ⟨t, g⟩ := some_normal (i.mpr b)
  have j := s a b ((g.mono (subset_univ R)).change a e) (f.mono (subset_univ R))
  have w := ((h a).on_sheet (i.mpr b) g).mul j
  rwa [div_mul_div_cancel] at w

/-- Local lifts on whole sources of adapted charts. -/
theorem around (b : x ∈ p.support) :
    ∃ U u, IsOpen U ∧ x ∈ U ∧ PhaseOn p U u := by
  obtain ⟨c, a, h⟩ := p.exists_flattening_chart x b
  refine ⟨c.source, unitDirection ∘ Phases.normalProjection c, c.open_source, a, ?_⟩
  intro y hy
  by_cases j : y ∈ p.support
  · refine .carried j (from_chart c h hy j) ?_
    rw [div_self']
    exact continuousWithinAt_const
  exact .bare j ((contAt_unitDirection (x := (c y).2) (mt (h y hy).1.mp j)
    ).comp (f := Phases.normalProjection c) (x := y) (c.continuousAt hy).snd).continuousWithinAt

lemma cover_piece (closed : IsClosed (p.support ∩ R)) (x : M) :
    ∃ U u, IsOpen U ∧ x ∈ U ∧ PhaseOn p (R ∩ U) u := by
  by_cases b : x ∈ p.support ∩ R
  · obtain ⟨U, u, o, a, h⟩ := around b.1
    exact ⟨_, _, o, a, h.mono inter_subset_right⟩
  exact ⟨_, fun _ => 1, closed.isOpen_compl, b, fun y a => .bare (fun g =>
    a.2 (And.intro g a.1)) continuousWithinAt_const⟩

end PhaseOn

end

end OAI.Geometry.Skein.SeparatingCut.Phases

namespace OAI.Geometry.Skein.SeparatingCut.Phases

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {d : ℕ} {p : FramedSubmanifold E M d} {R : Set M} {x : M} {n : M → Euclidean 2}
variable {D N : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace N] [ChartedSpace D N]
  {e : ℕ} {q : FramedSubmanifold D N e} {P : Set N} {f : M → N}

/-- p is, near x, the transverse pullback of q (frame formula just at x). -/
structure PullsBackFrame (p : FramedSubmanifold E M d) (q : FramedSubmanifold D N e) (f : M → N)
    (x : M) :
    Prop where
  smooth : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ f x
  mem : ∀ᶠ y in 𝓝 x, y ∈ p.support ↔ f y ∈ q.support
  frame : p.frame x = (q.frame (f x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) f x)

lemma PullsBackFrame.mem_iff (h : PullsBackFrame p q f x) : x ∈ p.support ↔ f x ∈ q.support :=
  h.mem.self_of_nhds

lemma PullsBackFrame.normal (h : PullsBackFrame p q f x)
    {m} (g : Normal q (f x) m) :
    Normal p x (m ∘ f) where
  smooth := g.smooth.comp _ h.smooth
  tangent := (mfderiv_comp _ (g.smooth.mdifferentiableAt (by simp))
      (h.smooth.mdifferentiableAt (by simp))).trans
    ((congrArg (fun k : D →L[ℝ] Euclidean 2 => k.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) f x))
      g.tangent).trans h.frame.symm)
  vanish := by
    have v := g.vanish
    rw [nhdsWithin_univ] at v
    rw [nhdsWithin_univ]
    filter_upwards [h.smooth.continuousAt.eventually v, h.mem] with y z i
    exact fun b => z (i.mp b)

lemma PhaseAt.pull {u} (k : PhaseAt q P u (f x))
    (h : PullsBackFrame p q f x) (g : MapsTo f R P) :
    PhaseAt p R (u ∘ f) x := by
  have a := h.smooth.continuousAt.continuousWithinAt (s := R)
  by_cases b : x ∈ p.support
  · have j := h.mem_iff.mp b
    obtain ⟨m, v⟩ := some_normal j
    exact .carried b (h.normal v) ((k.on_sheet j v).comp a g)
  exact .bare b ((k.off (mt h.mem_iff.mpr b)).comp a g)

lemma PhaseOn.pull {u} (k : PhaseOn q P u)
    (h : ∀ x ∈ R, PullsBackFrame p q f x) (g : MapsTo f R P) :
    PhaseOn p R (u ∘ f) :=
  fun x a => (k (g a)).pull (h x a) g

/-- Can pull phase by a continuous map keeping f unchanged, if f pulls the sheet data (at both
test points). Used within a collar with f being the projection to the cross section. -/
lemma PhaseAt.vary {u} {r : M → M} (k : PhaseAt p R u (r x))
    (a : x ∈ R) (j : ContinuousWithinAt r R x) (g : MapsTo r R R)
    (h : PullsBackFrame p q f x) (h' : PullsBackFrame p q f (r x))
    (e : f ∘ r =ᶠ[𝓝[R] x] f) :
    PhaseAt p R (u ∘ r) x := by
  have e₀ : f (r x) = f x := by
    have t : (f ∘ r) x = f x := by exact mem_of_mem_nhdsWithin (s := R) a e
    exact t
  have i : r x ∈ p.support ↔ x ∈ p.support := by
    rw [h'.mem_iff, e₀, h.mem_iff]
  by_cases b : x ∈ p.support
  · obtain ⟨m, z⟩ := some_normal (h.mem_iff.mp b)
    have z' : Normal q (f (r x)) m := e₀.symm ▸ z
    have w := (k.on_sheet (i.mpr b) (h'.normal z')).comp j g
    refine .carried b (h.normal z)
      (w.congr_of_eventuallyEq ?_ ?_)
    · filter_upwards [e] with y hy
      exact congrArg (fun t => u (r y) / unitDirection (m t)) hy.symm
    · exact congrArg (fun t => u (r x) / unitDirection (m t)) e₀.symm
  exact .bare b ((k.off (mt i.mp b)).comp j g)

end

end OAI.Geometry.Skein.SeparatingCut.Phases

/-! For both open splitting collar and radial port collar. -/

namespace OAI.Geometry.Skein.SeparatingCut.Phases

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {M Y : Type} [TopologicalSpace M] [ChartedSpace AmbientSpace M]
  [TopologicalSpace Y] [ChartedSpace (Euclidean 3) Y]

local instance : ChartedSpace (ℝ × Euclidean 3) (ℝ × Y) :=
  prodChartedSpace ℝ ℝ (Euclidean 3) Y

/-- Allow either kind of collar here. Use at points where the chart-like diffeomorphism is
defined. -/
abbrev Tube (Y M : Type) [TopologicalSpace M] [ChartedSpace AmbientSpace M]
    [TopologicalSpace Y] [ChartedSpace (Euclidean 3) Y] :=
  Manifold.SmoothPartialEquiv (ℝ × Euclidean 3) AmbientSpace (ℝ × Y) M

variable {p : FramedSubmanifold AmbientSpace M 2} {x : M} {B : FramedSubmanifold (Euclidean 3) Y 1}
  {C : Tube Y M}

/-- Cross section coordinate of ambient collar. -/
def coreY (C : Tube Y M) : M → Y := Prod.snd ∘ C.symm

/-- In germs around x identify p with product on B. -/
structure ProductAt (C : Tube Y M) (p : FramedSubmanifold AmbientSpace M 2)
    (B : FramedSubmanifold (Euclidean 3) Y 1) (x : M) : Prop where
  located : x ∈ C.target
  read : ∀ᶠ y in 𝓝 x, ∀ v, p.frame y v =
    B.frame (coreY C y) ((C.symm.tangent y) v).2

lemma ProductAt.eventually (h : ProductAt C p B x) : ∀ᶠ y in 𝓝 x, ProductAt C p B y :=
  ((eventually_eventually_nhds.mpr h.read).and
    (C.open_target.eventually_mem h.located)).mono fun _ i => ⟨i.2, i.1⟩

lemma ProductAt.by_source {z} (s : z ∈ C.source)
    (e : ∀ᶠ w in 𝓝 z, ∀ v,
      p.frame (C w) (C.tangent w v) = B.frame w.2 v.2) :
    ProductAt C p B (C z) where
  located := C.mem_target s
  read := by
    rw [C.eventually_iff_comp s]
    filter_upwards [e, C.open_source.mem_nhds s] with w h a
    intro v
    obtain ⟨u, rfl⟩ := (C.tangentIso a).surjective v
    rw [show coreY C (C w) = w.2 from congrArg Prod.snd (C.symm_apply_apply a),
      show C.symm.tangent (C w) ((C.tangentIso a) u) = u from (C.tangentIso a).symm_apply_apply u]
    exact h u

lemma ProductAt.mem_iff (h : ProductAt C p B x) :
    x ∈ p.support ↔ coreY C x ∈ B.support := by
  have e := h.read.self_of_nhds
  rw [← p.frame_ne, ← B.frame_ne]
  refine ⟨fun g i => g ?_, fun g i => g ?_⟩
  · simp [DFunLike.ext_iff, e, i]
  ext u : 1
  obtain ⟨v, t⟩ := (C.symm.tangentIso h.located).surjective ((0 : ℝ), u)
  rw [← show (C.symm.tangent x v).2 = u from congrArg Prod.snd t, ← e, i]; rfl

private lemma snd_smooth :
    ContMDiff 𝓘(ℝ, ℝ × Euclidean 3) (𝓡 3) ∞ (Prod.snd : ℝ × Y → Y) := by
  rw [modelWithCornersSelf_prod]; exact contMDiff_snd

private lemma snd_diff (z : ℝ × Y) : mfderiv 𝓘(ℝ, ℝ × Euclidean 3) (𝓡 3)
    (Prod.snd : ℝ × Y → Y) z = ContinuousLinearMap.snd ℝ ℝ (Euclidean 3) := by
  have e := mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (x := z)
  rw [← modelWithCornersSelf_prod] at e
  exact e

lemma ProductAt.pullsBackFrame (h : ProductAt C p B x) : PullsBackFrame p B (coreY C) x where
  smooth := snd_smooth.contMDiffAt.comp x (C.symm.contMDiffAt h.located)
  mem := h.eventually.mono fun _ i => i.mem_iff
  frame := by
    unfold coreY
    rw [mfderiv_comp _ (snd_smooth.mdifferentiable (by simp) _)
        (C.symm.mdifferentiableAt (by simp) h.located), snd_diff]
    exact DFunLike.ext _ _ h.read.self_of_nhds

-- Also read link from the sheet, by section at fixed time.
def slice (C : Tube Y M) (t : ℝ) : Y → M := C ∘ (Prod.mk t)

lemma core_take (C : Tube Y M) {t y} (s : (t, y) ∈ C.source) :
    coreY C (slice C t y) = y := congrArg Prod.snd (C.symm_apply_apply s)

lemma ProductAt.takes {t : ℝ} {y : Y} (s : (t, y) ∈ C.source)
    (h : ProductAt C p B (slice C t y)) :
    PullsBackFrame B p (slice C t) y := by
  have a : ContMDiffAt (𝓡 3) (𝓡 4) ∞ (slice C t) y := by
    refine (C.contMDiffAt s).comp (f := Prod.mk t) y ?_
    rw [modelWithCornersSelf_prod]
    exact contMDiffAt_const.prodMk contMDiffAt_id
  have g := h.pullsBackFrame
  have i : coreY C ∘ slice C t =ᶠ[𝓝 y] id :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (C.symm_comp_eventuallyEq_id s)
    |>.mono fun _ w => congrArg Prod.snd w
  refine ⟨a, ?_, ?_⟩
  · filter_upwards [a.continuousAt.eventually g.mem, i] with z m e
    exact (show slice C t z ∈ p.support ↔ z ∈ B.support by
      rwa [show coreY C (slice C t z) = z from e] at m).symm
  have d := (mfderiv_comp _ (g.smooth.mdifferentiableAt (by simp))
    (a.mdifferentiableAt (by simp))).symm.trans ((i.mfderiv_eq).trans mfderiv_id)
  rw [g.frame]
  ext v : 1
  rw [core_take C s]
  exact congrArg (B.frame y) (DFunLike.congr_fun d v).symm

end

end OAI.Geometry.Skein.SeparatingCut.Phases

/-! ## Ratio comparison including at the collars -/

namespace OAI.Geometry.Skein.SeparatingCut.Phases

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {M Y : Type} [TopologicalSpace M] [ChartedSpace AmbientSpace M]
  [TopologicalSpace Y] [ChartedSpace (Euclidean 3) Y]

local instance : ChartedSpace (ℝ × Euclidean 3) (ℝ × Y) :=
  prodChartedSpace ℝ ℝ (Euclidean 3) Y

variable {p : FramedSubmanifold AmbientSpace M 2} {x : M} {B : FramedSubmanifold (Euclidean 3) Y 1}
  {C : Tube Y M}

abbrev LinkChart (Y : Type) [TopologicalSpace Y] [ChartedSpace (Euclidean 3) Y] :=
  Manifold.SmoothPartialEquiv (Euclidean 3) (SliceModel 1) Y (SliceModel 1)

variable (c : LinkChart Y)

-- Product chart id × c.
private def extend :
    Manifold.SmoothPartialEquiv (ℝ × Euclidean 3) (ℝ × SliceModel 1) (ℝ × Y)
      (ℝ × SliceModel 1) where
  toFun w := (w.1, c w.2)
  invFun w := (w.1, c.symm w.2)
  source := Prod.snd ⁻¹' c.source
  target := Prod.snd ⁻¹' c.target
  open_source := c.open_source.preimage continuous_snd
  open_target := c.open_target.preimage continuous_snd
  map_source' _ h := c.mem_target h
  map_target' _ h := c.mem_source h
  left_inv' _ h := Prod.ext rfl (c.symm_apply_apply h)
  right_inv' _ h := Prod.ext rfl (c.apply_symm_apply h)
  contMDiffOn_toFun := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiffOn_prod_module_iff _).mpr
      ⟨contMDiff_fst.contMDiffOn, c.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ h => h)⟩
  contMDiffOn_invFun := by
    nth_rw 2 [modelWithCornersSelf_prod]
    exact (contMDiffOn_prod_iff _).mpr
      ⟨contDiff_fst.contMDiff.contMDiffOn, c.symm.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn
        (fun _ h => h)⟩

abbrev TangentModel := ℝ × Euclidean 1

abbrev ProductModel := TangentModel × Euclidean 2

def collarChart (C : Tube Y M) :
    Manifold.SmoothPartialEquiv AmbientSpace ProductModel M ProductModel :=
  (C.symm.trans (extend c)).trans
    (ofLinearEquiv (ContinuousLinearEquiv.prodAssoc ℝ ℝ (Euclidean 1) (Euclidean 2)).symm)

lemma collarChart_adapt (h : ProductAt C p B x)
    (a : x ∈ (collarChart c C).source)
    (n : Normal B (coreY C x) (Phases.normalProjection c)) :
    p.frame x = (ContinuousLinearMap.snd ℝ TangentModel (Euclidean 2)).comp
      ((collarChart c C).tangent x) := by
  let D := ContinuousLinearMap.snd ℝ TangentModel (Euclidean 2)
  have t : Normal p x (D ∘ collarChart c C) := h.pullsBackFrame.normal n
  rw [← t.tangent, mfderiv_comp _ (D.contMDiff.mdifferentiable (n := ∞) (by simp) _)
    ((collarChart c C).mdifferentiableAt (by simp) a), mfderiv_eq_fderiv, D.hasFDerivAt.fderiv]
  rfl

variable {R : Set M} (h : ProductAt C p B x) (a : x ∈ R) (b : x ∈ p.support)
  (W : ℝ → Prop)
  (detect : ∀ᶠ y in 𝓝 x, y ∈ R ↔ W (C.symm y).1)

include h a b detect in
theorem ProductAt.normalCompatibleAt : NormalCompatibleAt p R x := by
  have m := h.mem_iff.mp b
  obtain ⟨e, s, f⟩ := B.exists_flattening_chart _ m
  let t := collarChart e C
  have i : x ∈ t.source := ⟨⟨h.located, s⟩, by trivial⟩
  have j : (t x).2 = 0 := (f _ s).1.mpr m
  refine normalCompatibleAt_of_chart t i j (collarChart_adapt e h i (from_chart e f s m)) ?_ a b
  rw [eventually_nhdsWithin_iff]
  have k := cont_projection t i j
  filter_upwards [detect, k.eventually detect, k.eventually h.eventually,
    k (t.open_source.mem_nhds i), projection_coords t i j] with y y1 y2 y3 y4 y5
  have i' : coreY C (projection t y) ∈ e.source :=
    (show projection t y ∈ t.source from y4).1.2
  have z' : (e (coreY C (projection t y))).2 = 0 := congrArg Prod.snd y5
  have eq : (C.symm (projection t y)).1 = (C.symm y).1 :=
    congrArg (fun v : ProductModel => v.1.1) y5
  intro hy
  exact ⟨y2.mpr (eq.symm ▸ y1.mp hy), y3.mem_iff.mpr ((f _ i').1.mp z')⟩

end

end OAI.Geometry.Skein.SeparatingCut.Phases

/-! ## Assembling lifts -/

namespace OAI.Geometry.Skein.SeparatingCut.Phases

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

section Hyp
variable {M : Type} [TopologicalSpace M]

/-- Circle-valued Čech 1-cocycles are coboundaries, on R. -/
def CircleCocyclesSplit (R : Set M) : Prop :=
  ∀ (U : M → Set M),
    (∀ i, IsOpen (U i)) → (∀ i, i ∈ U i) →
    ∀ (g : M → M → M → Circle),
      (∀ i j, ContinuousOn (g i j) (R ∩ U i ∩ U j)) →
      (∀ i j k, EqOn (g i j * g j k) (g i k) (R ∩ U i ∩ U j ∩ U k)) →
      ∃ v : M → M → Circle, (∀ i, ContinuousOn (v i) (R ∩ U i)) ∧
        (∀ i j, EqOn (g i j) (v i / v j) (R ∩ U i ∩ U j))

/-- Continuous logarithms on R. -/
def HasCircleLogs (R : Set M) : Prop :=
  ∀ (u : M → Circle), ContinuousOn u R →
    ∃ f : M → ℝ, ContinuousOn f R ∧ EqOn u (Circle.exp ∘ f) R

end Hyp
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {d : ℕ} {p : FramedSubmanifold E M d} {R : Set M} {x : M} {n : M → Euclidean 2}

theorem phase_of_split (s : CircleCocyclesSplit R)
    (h : IsClosed (p.support ∩ R)) : ∃ u, PhaseOn p R u := by
  choose U u o a w using PhaseOn.cover_piece h
  let g := fun i j => u j / u i
  have e (i j k) : EqOn (g i j * g j k) (g i k) (R ∩ U i ∩ U j ∩ U k) := by
    unfold g
    rw [mul_comm, div_mul_div_cancel]; intro _ _; rfl
  obtain ⟨v, c, k⟩ := s U o a g (fun i j =>
    ((w j).mono (inter_subset_inter_left _ inter_subset_left)).ratio
      ((w i).mono inter_subset_left)) e
  refine ⟨fun x => v x x * u x x, fun x b => ?_⟩
  have t := ((w x).twist (c x)) ⟨b, a x⟩
  have j : R ∩ U x ∈ 𝓝[R] x :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((o x).mem_nhds (a x)))
  refine (t.nearer j).congr b ?_
  filter_upwards [j] with y d
  have z : u y y / u x y = v x y / v y y := k x y ⟨d, a y⟩
  change v y y * u y y = v x y * u x y
  rw [mul_comm]
  exact div_eq_div_iff_mul_eq_mul.mp z

theorem compare_of_logs (l : HasCircleLogs R)
    {u v} (g : PhaseOn p R u) (h : PhaseOn p R v) :
    ∃ f : M → ℝ, ContinuousOn f R ∧ EqOn ((Circle.exp ∘ f)*u) v R := by
  obtain ⟨f, j, i⟩ := l _ (h.ratio g)
  refine ⟨f, j, fun x a => ?_⟩
  change (Circle.exp ∘ f) x * u x = v x
  rw [← i a, Pi.div_apply, div_mul_cancel]

end

end OAI.Geometry.Skein.SeparatingCut.Phases
