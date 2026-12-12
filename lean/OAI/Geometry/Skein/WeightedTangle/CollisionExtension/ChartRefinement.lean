import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.MovingCharts

/-!
Local charts covering a family of double points can be shrunk and refined, with uniform bounds over
compact fibers.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

section
variable {A B : OpenManifold 3} {p : P} {x : A.X} {y : B.X}

lemma InverseChart.return_same {f g} (h : InverseChart p x y f g) (r : LocalDiffeoAt A B (f p) x) :
    ∀ᶠ z : P × B.X in 𝓝 (p, y), inverseGerm x (f z.1) z.2 = g z.1 z.2 := by
  filter_upwards [h.symm.tendsto.eventually (return_left h.src r), h.right]
    with z e j
  exact ((congrArg _ j.symm).trans e)

lemma InverseChart.congr {f g} (h : InverseChart p x y f g)
    {g' : P → B.X → A.X}
    (e : ∀ᶠ z : P × B.X in 𝓝 (p, y), g z.1 z.2 = g' z.1 z.2) :
    InverseChart p x y f g' :=
  ⟨h.base, h.src, ((h.tendsto.eventually e).and h.left).mono
    (fun _ k => k.1.symm.trans k.2), h.tgt.congr e,
    (e.and h.right).mono fun _ k => (congrArg _ k.1.symm).trans k.2⟩

variable {o : Orientation.Field A} {w : Bool → P → Frame A}

lemma Straightening.reg {f e} (h : Straightening o w p x f e) :
    LocalDiffeoAt A ChartSpace (f p) x :=
  h.plot.smoothGerm.self_of_nhds.localDiffeoAt h.positiveCoordinates.pos.bij

lemma Straightening.reindex (j : Q ⟶ P) {s : Q} {f e} (h : Straightening o w (j s) x f e) :
    Straightening o (fun i t => w i (j t)) s x (fun t => f (j t)) (fun t => e (j t)) := by
  have c : Tendsto (fun z : Q × A.X => (j z.1, z.2)) (𝓝 (s, x)) (𝓝 (j s, x)) :=
    ((tendsto_prismMap j s).comp (continuous_fst.continuousAt (x := (s, x)))).prodMk_nhds continuous_snd.continuousAt
  exact ⟨h.plot.reindex j, h.diff.reindex j, h.base, h.center, h.positiveCoordinates,
      fun i => c.eventually (h.lines i)⟩

lemma OnLine.blend {v u i s t} (l : OnLine i s v) (m : OnLine i t u)
    (a b : ℝ) :
    OnLine i (a • s + b • t) (a • v + b • u) := by
  unfold OnLine
  rw [l, m, map_add, map_smul, map_smul, axialProjection_linePoint, axialProjection_linePoint]
  cases i <;> simp only [linePoint, shift, Bool.cond_false, Bool.cond_true] <;> module

lemma d_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n} {e : Module.finrank ℝ E = n} {f : A.X → E} (h : SmoothAt A (.self E e) f x) (a : ℝ) :
    derivAt A (.self E e) (fun v => a • f v) x = a • derivAt A (.self E e) f x := by
  rw [(smoothAt_const (B := R) a).d_smul h, d_const]
  ext1 v
  simp

lemma Straightening.blend {q r e d} (h : Straightening o w p x q e) (k : Straightening o w p x r d)
    {f g : P → ℝ} (u : PlotValAt R f p) (v : PlotValAt R g p)
    (a : 0 ≤ f p) (b : 0 ≤ g p) (c : f p + g p = 1) :
    Straightening o w p x (fun t y => f t • q t y + g t • r t y)
      (fun t => f t • e t + g t • d t) := by
  have s := u.use.smul h.plot
  have t := v.use.smul k.plot
  refine ⟨s.add t, (PlotAt.smul u h.diff).add (PlotAt.smul v k.diff),
    by simp [h.base,k.base],by simp [h.center,k.center],?_,fun i => ?_⟩
  · erw [s.smoothGerm.self_of_nhds.d_add t.smoothGerm.self_of_nhds,
      d_scale (show SmoothAt A ChartSpace (q p) x from h.plot.smoothGerm.self_of_nhds),
      d_scale (show SmoothAt A ChartSpace (r p) x from k.plot.smoothGerm.self_of_nhds)]
    exact h.positiveCoordinates.blend A.atlas.dim k.positiveCoordinates a b c
  · filter_upwards [h.lines i, k.lines i] with z n m y
    exact (n y).blend (m y) _ _

end

abbrev Time := Topology.Prism.interval

abbrev cylinder (P : Topology.Prism) := P.prod Time

abbrev baseProjection : CollisionExtension.cylinder P ⟶ P := Topology.Prism.fst P Time

abbrev timeProjection : CollisionExtension.cylinder P ⟶ Time := Topology.Prism.snd P Time

abbrev timeValue (y : CollisionExtension.cylinder P) : ℝ := (timeProjection y).val

abbrev pointAt (p : P) (t : Time) := Topology.Prism.pair p t

lemma time_plot : PlotScalar (fun y : Time => y.val) :=
  PlotVal.of_coord (P := Time) id (fun _ => (smoothAt_self_iff ..).mpr
      (.of_forall fun _ => contDiffAt_id))

lemma axialProjection_plot : PlotScalar (timeValue (P := P)) := time_plot.reindex timeProjection

lemma join_inverseChart {A : OpenManifold 3} {x : A.X} {p : P}
    {q₀ q₁} {F₀ F₁}
    (h₀ : InverseChart (A := A) (B := ChartSpace) p x (0 : PortCoordinates) q₀ F₀)
    (h₁ : InverseChart (A := A) (B := ChartSpace) p x (0 : PortCoordinates) q₁ F₁)
    (r₀ : LocalDiffeoAt A ChartSpace (q₀ p) x)
    (r₁ : LocalDiffeoAt A ChartSpace (q₁ p) x)
    (q : CollisionExtension.cylinder P → A.X → PortCoordinates)
    (hL : ∀ y : CollisionExtension.cylinder P, timeValue y = 0 → q y = q₀ (baseProjection y))
    (hR : ∀ y : CollisionExtension.cylinder P, timeValue y = 1 → q y = q₁ (baseProjection y))
    (good : ∀ t : Time, InverseChart (B := ChartSpace) (pointAt p t) x (0 : PortCoordinates)
      q (fun y => inverseGerm x (q y))) :
    ∃ F,
      (∀ t : Time, InverseChart (A := A) (B := ChartSpace) (pointAt p t) x
          (0 : PortCoordinates) q F) ∧
      (∀ y, F (pointAt y 0) = F₀ y) ∧ (∀ y, F (pointAt y 1) = F₁ y) := by
  refine ⟨fun y => if timeValue y = 0 then F₀ (baseProjection y)
    else if timeValue y = 1 then F₁ (baseProjection y) else inverseGerm x (q y), ?_,
    fun _ => ite_eq_left rfl, fun _ => (ite_eq_right (show (1:ℝ) ≠ 0 by norm_num)).trans (ite_eq_left rfl)⟩
  intro t
  apply (good t).congr
  have c :
      Tendsto (fun z : (CollisionExtension.cylinder P) × PortCoordinates => (baseProjection z.1,
            z.2))
      (𝓝 (pointAt p t, 0)) (𝓝 (p, 0)) :=
    ((tendsto_prismMap baseProjection (pointAt p t)).comp (continuous_fst.continuousAt (x := (pointAt p t, (0 : PortCoordinates))))).prodMk_nhds
      continuous_snd.continuousAt
  filter_upwards [c.eventually (h₀.return_same r₀), c.eventually (h₁.return_same r₁)]
    with z a b
  split_ifs with e e
  · rw [hL _ e]; exact a
  · rw [hR _ e]; exact b
  · rfl

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)}

variable {T : ChartBounds} {D D' : P → LinearChart M} {p : P} {z : M.inside.X}

lemma UniformChart.blend (h : UniformChart T x D) (j : UniformChart T x D') (a : Plot x)
    (l : CenteredCollision (D p) z) (r : CenteredCollision (D' p) z) :
    ∃ C : LocalChartFamily (CollisionExtension.cylinder P) M,
      (∀ t, BasedAtCollision (profile x ∘ baseProjection) C (pointAt p t) z) ∧
      ∀ v y, C.cut v (pointAt y 0) = (D y).resize v ∧
        C.cut v (pointAt y 1) = (D' y).resize v := by
  obtain ⟨q₀, b₀, f₀⟩ := h.straightening a l
  obtain ⟨q₁, b₁, f₁⟩ := j.straightening a r
  change P → M.inside.X → PortCoordinates at q₀ q₁
  have key :=
    (h.validChart p).clears ((h.validChart p).at_zone l) ((j.validChart p).orderedCollision r)
  rw [key] at f₁
  let q (y : CollisionExtension.cylinder P) (v : M.inside.X) : PortCoordinates :=
    (1 - timeValue y) • q₀ (baseProjection y) v + timeValue y • q₁ (baseProjection y) v
  let e (y : CollisionExtension.cylinder P) :=
    (1 - timeValue y) • (D (baseProjection y)).offset + timeValue y • (D' (baseProjection y)).offset
  have diff : PlotScalar (fun y : CollisionExtension.cylinder P => 1 - timeValue y) :=
    fun y => PlotAt.sub (PlotVal.const (A := R) (1 : ℝ) y) (axialProjection_plot y)
  have focus (t) : Straightening M.inside.orientation
      (fun i y => (x (baseProjection y)).profile ((D p).weights i)) (pointAt p t) z q e :=
    (Straightening.reindex baseProjection (s := pointAt p t) f₀).blend (Straightening.reindex baseProjection (s := pointAt p t) f₁)
       (diff _) (axialProjection_plot _) (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _)
  obtain ⟨F, d, left, right⟩ := join_inverseChart b₀.symm b₁.symm f₀.reg f₁.reg q
    (by intro y eq; funext; simp [q, eq])
    (by intro y eq; funext; simp [q, eq])
    (fun t => inverseChart (focus t).plot (focus t).reg (focus t).base)
  refine ⟨⟨(D p).weights, F, e, q⟩,
    fun t => ⟨(h.validChart p).orderedCollision l,focus t,d t⟩, fun v y => ⟨?_,?_⟩⟩
  · have s : e (pointAt y 0) = (D y).offset := by
      simp only [e, show timeValue (pointAt y 0) = 0 from rfl, sub_zero, one_smul, zero_smul,
          add_zero]
      rfl
    simp only [LocalChartFamily.cut, left, s, h.key p y]
    rfl
  · have s : e (pointAt y 1) = (D' y).offset := by
      simp only [e, show timeValue (pointAt y 1) = 1 from rfl, sub_self, zero_smul, one_smul,
          zero_add]
      rfl
    simp only [LocalChartFamily.cut, right, s, ← key, j.key p y]
    rfl

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)}

abbrev ChartFamilies (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2) :=
  List (P → LinearChart M)

/-- At a point (including piecewise derivatives there). -/
structure ChartsAt (T : ChartBounds) (x : ∀ p, Term X g (t p) (s p))
    (l : ChartFamilies P M) (p : P) : Prop where
  print : ∀ D ∈ l, ValidChartAt T x D p
  separate : l.Pairwise (fun D E => Disjoint (zone T (D p)) (zone T (E p)))
  cover : ∀ z, Collision (x p).profile z → ∃ D ∈ l, CenteredCollision (D p) z

structure CoversByCharts (T : ChartBounds) (x : ∀ p, Term X g (t p) (s p))
    (l : ChartFamilies P M) : Prop where
  chartsAt (p) : ChartsAt T x l p
  key : ∀ D ∈ l, ∀ p q, (D p).weights = (D q).weights

def pullCharts {A : Type} (j : Q ⟶ P) (l : List (P → A)) : List (Q → A) :=
  l.map fun D p => D (j p)

variable {T : ChartBounds} {l k : ChartFamilies P M}

lemma CoversByCharts.uniformChart (r : CoversByCharts T x l) {D} (m : D ∈ l) : UniformChart T x D :=
  ⟨fun p => (r.chartsAt p).print _ m, r.key _ m⟩

lemma coversByCharts_pull (j : Q ⟶ P) (r : ∀ p, ChartsAt T x l (j p))
    (key : ∀ D ∈ l, ∀ p q, (D p).weights = (D q).weights) :
    CoversByCharts T (fun p => x (j p)) (pullCharts j l) where
  chartsAt p := {
    print := by
      simp only [pullCharts, List.forall_mem_map]
      exact fun D m => ((r p).print D m).reindex j
    separate := List.pairwise_map.mpr (r p).separate
    cover := fun z h => by
      obtain ⟨D, m, d⟩ := (r p).cover z h
      exact ⟨fun p => D (j p), List.mem_map.mpr ⟨D, m, rfl⟩, d⟩
  }
  key := by
    simp only [pullCharts, List.forall_mem_map]
    exact fun D m _ _ => key D m _ _

lemma CoversByCharts.reindex (r : CoversByCharts T x l) (j : Q ⟶ P) :
    CoversByCharts T (fun p => x (j p)) (pullCharts j l) :=
  coversByCharts_pull j (fun _ => r.chartsAt _) r.key

lemma ChartsAt.disjoint_regions {p} (r : ChartsAt T x l p) {d e}
    (m : d ∈ l) (n : e ∈ l) (g : d ≠ e) :
    Disjoint (zone T (d p)) (zone T (e p)) := by
  let : Std.Symm (fun d e : P → LinearChart M =>
      Disjoint (zone T (d p)) (zone T (e p))) := ⟨fun _ _ h => h.symm⟩
  exact r.separate.forall m n g

def timeSlice (P : Topology.Prism) (t : Time) : P ⟶ CollisionExtension.cylinder P :=
  Topology.Prism.liftProd (𝟙 _) (Topology.Prism.const P t)

/-- Identify resolutions via restriction of the list or homotopy. -/
inductive CommonRefinement (T : ChartBounds) (x : ∀ p, Term X g (t p) (s p)) :
    ChartFamilies P M → ChartFamilies P M → Prop
  | sub {l k : _} : CoversByCharts T x l → CoversByCharts T x k → k ⊆ l → CommonRefinement T x l k
  | path {l : _} (r : CoversByCharts T (fun y : CollisionExtension.cylinder P => x (baseProjection y)) l) :
      CommonRefinement T x (pullCharts (timeSlice P 0) l) (pullCharts (timeSlice P 1) l)
  | symm {l k : _} : CommonRefinement T x l k → CommonRefinement T x k l
  | trans {l k j : _} : CommonRefinement T x l k → CommonRefinement T x k j → CommonRefinement T x l j

lemma CommonRefinement.ends (h : CommonRefinement T x l k) :
    CoversByCharts T x l ∧ CoversByCharts T x k := by
  induction h with
  | sub r s _ => exact ⟨r,s⟩
  | path r => exact ⟨r.reindex (timeSlice P 0),r.reindex (timeSlice P 1)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ u v => exact ⟨u.1,v.2⟩

lemma CoversByCharts.nodup (a : CoversByCharts T x l) : l.Nodup := by
  apply (a.chartsAt P.point).separate.imp_of_mem
  rintro d _ m _ h rfl
  have z : center (d P.point) ∈ zone T (d P.point) :=
    ⟨_, ((a.uniformChart m).validChart _).center, rfl⟩
  exact disjoint_left.mp h z z

def resizeCharts (r : ℝ) (l : ChartFamilies P M) : ChartFamilies P M :=
  l.map fun D p => (D p).resize r

lemma shrink {r : ℝ} (a : CoversByCharts T x l) (sub : k ⊆ l)
    (le : ∀ D ∈ k, ∀ p, r ≤ (D p).radius)
    (b : CoversByCharts T x (resizeCharts r k)) :
    CommonRefinement T x l (resizeCharts r k) := by
  have nd : k.Nodup := List.Nodup.of_map _ b.nodup
  let s (D : P → LinearChart M) (y : CollisionExtension.cylinder P) :=
    (D (baseProjection y)).radius - timeValue y • ((D (baseProjection y)).radius - r)
  let f (D : P → LinearChart M) y := (D (baseProjection y)).resize (s D y)
  have bounds D (m : D ∈ k) y :
      s D y ≤ (D (baseProjection y)).radius ∧ r ≤ s D y := by
    have c : 0 ≤ timeValue y ∧ timeValue y ≤ 1 := (timeProjection y).prop
    dsimp only [s, smul_eq_mul]
    constructor <;> nlinarith [le D m (baseProjection y)]
  have tuned D (m : D ∈ k) :
      UniformChart T (fun y => x (baseProjection y)) (f D) := by
    have h := (a.uniformChart (sub m)).reindex baseProjection
    apply h.resize _ _ (fun y => (bounds D m y).1)
    · exact fun y => PlotAt.sub (h.scale y) (PlotAt.smul (axialProjection_plot y)
        (PlotAt.sub (h.scale y) (PlotVal.const (A := R) r y)))
    · intro y
      have j : RadiusControlsOffset ((D (baseProjection y)).resize r) :=
        ((b.uniformChart (D := fun p => (D p).resize r)
          (List.mem_map.mpr ⟨D, m, rfl⟩)).validChart _).toRadiusControlsOffset
      exact ⟨lt_of_lt_of_le j.radius (bounds D m y).2,
        j.bounds.trans (by exact div_le_div_of_nonneg_right (bounds D m y).2 (by norm_num))⟩
  have d : CoversByCharts T (fun y => x (baseProjection y)) (k.map f) := by
    refine ⟨fun y => ⟨List.forall_mem_map.mpr (fun D m => (tuned D m).prints y),
      List.pairwise_map.mpr ?_, fun z h => ?_⟩, List.forall_mem_map.mpr (fun D m => (tuned D m).key)⟩
    · exact nd.imp_of_mem fun {D E} m n j =>
        ((a.chartsAt (baseProjection y)).disjoint_regions (sub m) (sub n) j).mono
          (zone_resize (bounds D m y).1) (zone_resize (bounds E n y).1)
    · obtain ⟨_, m, c⟩ := (b.chartsAt (baseProjection y)).cover z h
      obtain ⟨D, u, rfl⟩ := List.mem_map.mp m
      exact ⟨f D, List.mem_map.mpr ⟨D, u, rfl⟩, c.1, c.2⟩
  have p₀ (D : P → LinearChart M) (y : P) :
      f D (timeSlice P 0 y) = D y := by
    change (D y).resize ((D y).radius - (0 : ℝ) • _) = _
    rw [zero_smul, sub_zero]; rfl
  have p₁ (D : P → LinearChart M) (y : P) :
      f D (timeSlice P 1 y) = (D y).resize r := by
    change (D y).resize ((D y).radius - (1 : ℝ) • ((D y).radius - r)) = _
    rw [one_smul, sub_sub_cancel]
  have u := CommonRefinement.path d
  simp only [pullCharts, List.map_map, Function.comp_def, p₀, p₁, List.map_id'] at u
  exact (CommonRefinement.sub a u.ends.1 sub).trans u

def locus (w : Profile M) : Set M.inside.X := {z | Collision w z}

variable {p : P}

lemma Plot.compact_locus (a : Plot x) : IsCompact (locus (x p).profile) := by
  have h := (a.compact_collision.inter_right
    (isClosed_eq continuous_fst (continuous_const (y := p)))).image continuous_snd
  convert h using 1
  ext z
  exact ⟨fun b => ⟨(p, z), ⟨b, rfl⟩, rfl⟩,
    by rintro ⟨⟨_,_⟩,⟨b,rfl⟩,rfl⟩; exact b⟩

lemma Plot.finite_locus (a : Plot x) (s : TransverseDoublePoints (x p).profile) :
    (locus (x p).profile).Finite := by
  let T : ChartBounds := ⟨1, one_pos, univ, univ_mem⟩
  have h z (hz : z ∈ locus (x p).profile) :
      ∀ᶠ y in 𝓝 z, y ∈ locus (x p).profile → y = z := by
    obtain ⟨D, g⟩ := localChartFamily a s hz
    obtain ⟨r, b⟩ := (cast_localChartFamily T (K := {p}) isCompact_singleton a
      (by simpa) (D:=D) (z:=z) (by simpa) univ_mem).exists
    have c := (b p rfl).self_of_nhds.1
    filter_upwards [((continuous_const.prodMk continuous_id).continuousAt).eventually
      (c.zone_near (c.validChart.at_zone (g.centeredCollision r)))] with y m n
    exact (c.validChart.collision_at_center m n).2.symm.trans (g.centeredCollision r).2
  obtain ⟨S, _, c⟩ := a.compact_locus.elim_nhds_subcover
    (fun z => {y | y ∈ locus (x p).profile → y = z}) h
  apply S.finite_toSet.subset
  intro y hy
  obtain ⟨z, m, e⟩ := mem_iUnion₂.mp (c hy)
  rw [show y = z from e hy]; exact m

lemma separate {A : Type} [TopologicalSpace A] [T2Space A]
    (K : Set A) [Finite K] :
    ∃ U : K → Set A, (∀ z, U z ∈ 𝓝 z.val) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) := by
  have h (i j : K) : ∃ s ∈ 𝓝 i.val, ∃ t ∈ 𝓝 j.val, i ≠ j → Disjoint s t := by
    by_cases e : i = j
    · exact ⟨_, univ_mem, _, univ_mem, fun n => (n e).elim⟩
    obtain ⟨_, _, a, b, m, n, d⟩ := t2_separation (Subtype.val_injective.ne e)
    exact ⟨_, a.mem_nhds m, _, b.mem_nhds n, fun _ => d⟩
  choose s u t v d using h
  exact ⟨fun i => (⋂ j, s i j) ∩ (⋂ j, t j i),
    fun i => inter_mem (iInter_mem.mpr (u i)) (iInter_mem.mpr fun j => v j i),
    fun i j e => (d i j e).mono
      (inter_subset_left.trans (iInter_subset _ j))
      (inter_subset_right.trans (iInter_subset _ i))⟩

section Family
variable {H : Set M.inside.X} [Fintype H]

def series (D : H → P → LinearChart M) : ChartFamilies P M :=
  Finset.univ.toList.map D

lemma series_all (D : H → P → LinearChart M) (b : (P → LinearChart M) → Prop) :
    (∀ d ∈ series D, b d) ↔ ∀ z, b (D z) := by rw [series,List.forall_mem_map]; simp

lemma eventually_valid_on_compact (T : ChartBounds) (a : Plot x) {K : Set P} (k : IsCompact K)
    (safe : ∀ p ∈ K, TransverseDoublePoints (x p).profile)
    (cover : ∀ p ∈ K, locus (x p).profile ⊆ H)
    {D : H → LocalChartFamily P M} (h : ∀ z : H, ∀ p ∈ K, BasedAtCollision (profile x) (D z) p z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ K, ∀ᶠ q in 𝓝 p,
      ChartsAt T x (series (fun z => (D z).cut r)) q := by
  have := M.inside.hausdorff
  obtain ⟨U, m, d⟩ := separate H
  filter_upwards [eventually_all.mpr (fun z => cast_localChartFamily T k a safe (h z) (m z))]
    with r j p b
  let E z := (D z).cut r
  have t := a.eventually_on_collisions (p := p) (fun y => ∃ z, y.2 ∈ zone T (E z y.1)) (by
    intro v hit
    let z : H := ⟨v, cover p b hit⟩
    have g := (j z p b).self_of_nhds.1
    exact (g.zone_near (g.validChart.at_zone ((h z p b).centeredCollision r))).mono fun _ e => ⟨z, e⟩)
  filter_upwards [eventually_all.mpr (fun z => j z p b), t] with q g s
  refine ⟨(series_all ..).mpr (fun z => (g z).1),
    List.pairwise_map.mpr ?_, fun v hit => ?_⟩
  · exact (Finset.nodup_toList _).imp fun {u v} n =>
      (d n).mono (g u).2 (g v).2
  obtain ⟨z, e⟩ := s v hit
  exact ⟨E z, List.mem_map.mpr ⟨z, by simp, rfl⟩, (g z).1.validChart.collision_at_center e hit⟩

lemma series_key (D : H → LocalChartFamily P M) (r) :
    ∀ F ∈ series (fun z => (D z).cut r), ∀ p q, (F p).weights = (F q).weights :=
  (series_all ..).mpr fun _ _ _ => rfl

end Family

lemma resolvable (T : ChartBounds) (a : Plot x) (safe : TransverseDoublePoints (x p).profile) :
    ∀ᶠ u in LocalReparam.net p, ∃ l, CoversByCharts T (fun q => x (u.map q)) l := by
  let H := locus (x p).profile
  have : Fintype H := (a.finite_locus safe).fintype
  choose D h using fun z : H => localChartFamily a safe z.prop
  obtain ⟨r, b⟩ :=
    (eventually_valid_on_compact T a (K := {p}) isCompact_singleton (by simpa) (by simp [H])
    (D:=D) (fun z q m => by rw [show q = p from m]; exact h z)).exists
  filter_upwards [LocalReparam.soon (b p rfl)] with u g
  exact ⟨_, coversByCharts_pull u.map g (series_key _ _)⟩

def fiber (p : P) : Set (CollisionExtension.cylinder P) := {y | baseProjection y = p}

lemma fiber_compact (p : P) : IsCompact (fiber p) := by
  have : CompactSpace (CollisionExtension.cylinder P) :=
    isCompact_iff_compactSpace.mp (CollisionExtension.cylinder P).cell.compact
  exact (isClosed_eq (continuous_iff_continuousAt.mpr (tendsto_prismMap baseProjection))
      continuous_const).isCompact

def localReparamCylinder {p : P} (u : LocalReparam p) :
    CollisionExtension.cylinder P ⟶ CollisionExtension.cylinder P :=
  Topology.Prism.liftProd (baseProjection ≫ u.map) timeProjection

lemma fiber_soon {B : CollisionExtension.cylinder P → Prop} (h : ∀ y ∈ fiber p, ∀ᶠ z in 𝓝 y, B z) :
    ∀ᶠ u in LocalReparam.net p, ∀ z, B (localReparamCylinder u z) := by
  have : CompactSpace (CollisionExtension.cylinder P) :=
    isCompact_iff_compactSpace.mp (CollisionExtension.cylinder P).cell.compact
  have c := ((isOpen_interior (s := {y | B y})).isClosed_compl.isCompact.image
    (continuous_iff_continuousAt.mpr (tendsto_prismMap baseProjection))).isClosed
  filter_upwards [LocalReparam.soon (c.isOpen_compl.eventually_mem (x := p)
    (fun ⟨y, n, e⟩ => n (mem_interior_iff_mem_nhds.mpr (h y e))))] with u g z
  exact interior_subset (not_not.mp fun n => g (baseProjection z) ⟨localReparamCylinder u z, n,
        rfl⟩)

def RadiusBound (r : ℝ) (l : ChartFamilies P M) :=
  ∀ D ∈ l, ∀ p, r ≤ (D p).radius

lemma eventually_radiusBound (a : CoversByCharts T x l) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), RadiusBound r l := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  apply (eventually_all_finite (List.finite_toSet l)).mpr
  intro D m
  have c : Continuous (fun p => (D p).radius) := PlotVal.continuous (a.uniformChart m).scale
  obtain ⟨q, _, h⟩ := isCompact_univ.exists_isMinOn
    ⟨P.point, trivial⟩ c.continuousOn
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ((a.uniformChart m).validChart q).radius)]
    with r hr p
  exact (show r ≤ (D q).radius from hr).trans (h trivial)

lemma link_edge {H : Set M.inside.X} [Fintype H] {D : H → P → LinearChart M}
    (a : CoversByCharts T x l) (m : ∀ z, D z ∈ l) {r : ℝ}
    (le : RadiusBound r l) {p : P} {u : LocalReparam p}
    {C : H → LocalChartFamily (CollisionExtension.cylinder P) M} {v : Time}
    (e : ∀ z y, (C z).cut r (pointAt y v) = (D z y).resize r)
    (b : CoversByCharts T (fun q => x (u.map (baseProjection q)))
       (pullCharts (localReparamCylinder u) (series (fun z => (C z).cut r)))) :
    CommonRefinement T (fun q => x (u.map q)) (pullCharts u.map l)
      (pullCharts (timeSlice P v) (pullCharts (localReparamCylinder u)
            (series (fun z => (C z).cut r)))) := by
  have c := b.reindex (timeSlice P v)
  have eq :
      pullCharts (timeSlice P v) (pullCharts (localReparamCylinder u)
          (series (fun z => (C z).cut r))) =
      resizeCharts r (series (fun z p => D z (u.map p))) := by
    simp only [pullCharts, series, resizeCharts, List.map_map, comp_def]
    exact congrArg (fun f => List.map f Finset.univ.toList)
      (funext fun z => funext fun p => e z (u.map p))
  rw [eq] at c ⊢
  refine shrink (a.reindex u.map) ?_
    ((series_all ..).mpr (fun z p => le _ (m z) (u.map p))) c
  exact fun _ d => ((series_all ..).mpr (fun z =>
    show (fun p => D z (u.map p)) ∈ pullCharts u.map l from
      List.mem_map.mpr ⟨_, m z, rfl⟩)) _ d

lemma overlap (a : Plot x) (safe : TransverseDoublePoints (x p).profile)
    (f : CoversByCharts T x l) (g : CoversByCharts T x k) :
    ∀ᶠ u in LocalReparam.net p,
      CommonRefinement T (fun q => x (u.map q)) (pullCharts u.map l) (pullCharts u.map k) := by
  let H := locus (x p).profile
  have : Fintype H := (a.finite_locus safe).fintype
  choose D m d using fun z : H => (f.chartsAt p).cover _ z.prop
  choose E n e using fun z : H => (g.chartsAt p).cover _ z.prop
  choose C c j using fun z => (f.uniformChart (m z)).blend (g.uniformChart (n z)) a (d z) (e z)
  have w := eventually_valid_on_compact T (a.reindex baseProjection) (fiber_compact p)
    (by intro y h; rw [show baseProjection y = p from h]; exact safe)
    (by intro y h; dsimp only; rw [show baseProjection y = p from h])
    (D := C)
    (by
      intro z y h
      have t := c z (timeProjection y)
      rw [show pointAt p (timeProjection y) = y by rw [← show baseProjection y = p from h]; rfl] at t
      exact t)
  obtain ⟨r, b, lf, lg⟩ :=
    (w.and ((eventually_radiusBound f).and (eventually_radiusBound g))).exists
  filter_upwards [fiber_soon b] with u q
  have r := coversByCharts_pull (localReparamCylinder u) q (series_key C r)
  exact (link_edge f m lf (fun z y => (j z _ y).1) r).trans
    ((CommonRefinement.path r).trans (link_edge g n lg (fun z y => (j z _ y).2) r).symm)

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
