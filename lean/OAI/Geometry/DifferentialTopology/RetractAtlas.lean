import OAI.Geometry.DifferentialTopology.LocalSmoothMaps

/-!
Compatible local charts give a smooth neighborhood retraction. In particular, compact Hausdorff
smooth manifolds admit this representation in their manifold dimension.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : Type} [TopologicalSpace X]

/-- Local retraction along a subset. -/
structure RetractsAt (p : X→E) (r : E→X) (x : X) : Prop where
 back : r ∘ p=ᶠ[𝓝 x] id
 smooth : SmoothAt (p ∘ r) (p x)

namespace RetractsAt
variable {p : X→E} {r s : E→X} {x : X}

lemma retract_apply (h : RetractsAt p r x) : r (p x) = x := h.back.eq_of_nhds

lemma tendsto (h : RetractsAt p r x) (d : IsEmbedding p) : Tendsto r (𝓝 (p x)) (𝓝 x) := by
 have c := d.tendsto_nhds_iff.mpr h.smooth.cont.tendsto
 rwa[h.retract_apply] at c

lemma eventually (h : RetractsAt p r x) (c : Continuous p) : ∀ᶠz in 𝓝 x, RetractsAt p r z := by
 filter_upwards[eventually_eventually_nhds.mpr h.back,
     c.continuousAt.eventually h.smooth.eventually]
 using fun _ a b => ⟨a, b⟩

lemma congr (h : RetractsAt p r x) (c : Continuous p) (e : s=ᶠ[𝓝 (p x)]r) : RetractsAt p s x := by
 use (e.comp_tendsto c.continuousAt.tendsto).trans h.back
 exact h.smooth.congr (e.fun_comp _)

open Classical in
private def update (p : X→E) (r s : E→X) (b : E→ℝ) (v : E) : X :=
 if b v = 0 then r v else s (blend b (p∘r) id v)

lemma adjust {b : E→ℝ}
    (d : IsEmbedding p)(q : RetractsAt p r x)(n : SmoothCutoff b)
    (m : p x ∈ tsupport b→RetractsAt p s x) : RetractsAt p (update p r s b) x := by
 by_cases a : p x ∈ tsupport b
 · specialize m a
   let u := blend b (p∘r) id
   have h : SmoothAt u (p x) := n.blend_off_smoothAt q.smooth id (fun _ => .id _)
   have z : u∘p=ᶠ[𝓝 x]p :=
     q.back.mono fun _ e=>by dsimp only [comp_apply,id_eq] at e; simp [u,blend,e]
   have S : RetractsAt p (s∘u) x := by
     constructor
     · exact (z.fun_comp s).trans m.back
     · exact h.compWith (z.eq_of_nhds.symm ▸ m.smooth)
   apply S.congr d.continuous
   filter_upwards[(q.tendsto d).eventually m.back] with v t
   by_cases i : b v = 0
   · simpa [update, u, i, blend] using t.symm
   exact ite_eq_right i
 apply q.congr d.continuous
 filter_upwards[(isClosed_tsupport _).compl_mem_nhds a] with v t using ite_eq_left
   (image_eq_zero_of_notMem_tsupport t)

lemma exists_global [CompactSpace X] [Nonempty X] (d : IsEmbedding p)
    (a : ∀x, ∃s, RetractsAt p s x) : ∃s, ∀x, RetractsAt p s x := by
 choose s c using a
 have t : ∀x : X, ∃b : E→ℝ, SmoothCutoff b ∧ (∀ᶠz in 𝓝 (p x), b z = 1) ∧
       ∀ y, p y ∈ tsupport b→RetractsAt p (s x) y := by
   intro x
   have o : IsOpen {y|RetractsAt p (s x) y}:=
      isOpen_iff_mem_nhds.mpr fun _ b => (show RetractsAt _ _ _ from b).eventually d.continuous
   obtain ⟨V, v, h⟩ := d.isInducing.isOpen_iff.mp o
   have P:p x∈V:=show x∈p ⁻¹' V by rw[h];exact c x
   obtain ⟨b, n, r, j⟩ := exists_smoothCutoff (isCompact_singleton (x := p x)) (by
       rintro _ rfl; exact v.eventually_mem P)
   rw[nhdsSet_singleton] at r
   exact ⟨b,n,r,fun y t=>show y∈{y|RetractsAt p (s x) y} from h ▸ show y∈p ⁻¹' V from j _ t⟩
 choose b B r j using t
 have g(x):x∈{y|∀ᶠu in 𝓝 (p y), b x u=1}:=r x
 let A (x:X):={y|∀ᶠu in 𝓝 (p y),b x u=1}
 have l (x y) (w : y ∈ A x) : RetractsAt p (s x) y :=
   j _ _ (subset_closure (show p y ∈ support (b x) from
      by rw[mem_support, (show b x (p y)=1 from (show ∀ᶠu in 𝓝 (p y), b x u=1 from w).self_of_nhds)]; simp))
 suffices h : ∀T : Finset X, ∃f, ∀ x ∈ T, ∀y ∈ A x, RetractsAt p f y by
   obtain ⟨I, n⟩ := isCompact_univ.elim_finite_subcover A
     (fun x=>isOpen_iff_mem_nhds.mpr <| fun y w=>
         d.continuous.continuousAt.eventually
             (eventually_eventually_nhds.mpr (show ∀ᶠu in _, _ from w)))
     (fun x _ => mem_iUnion.mpr ⟨x, g x⟩)
   obtain ⟨f, w⟩ := h I
   exact ⟨f, fun y => by obtain ⟨x, t, d⟩ := mem_iUnion₂.mp (n (mem_univ y));exact w _ t _ d⟩
 classical
 intro T; induction T using Finset.induction with
 | empty=>exact ⟨fun _=>Classical.arbitrary X,by simp⟩
 | @insert x T _ H=>
    obtain ⟨f, h⟩ := H
    use update p f (s x) (b x)
    intro z t y i
    rcases Finset.mem_insert.mp t with rfl|m
    · refine (l z y i).congr d.continuous ?_
      filter_upwards[show ∀ᶠu in 𝓝 (p y), b z u = 1 from i] with u e
      simp [update, e, blend]
    exact adjust d (h z m y i) (B x) (j x _)

end RetractsAt

structure RetractChart (X : Type) [TopologicalSpace X] where
 Y : Type
 [topology : TopologicalSpace Y]
 [smoothRetract : @SmoothRetract Y topology]
 chart : @OpenPartialHomeomorph X Y _ topology

attribute [instance] RetractChart.topology RetractChart.smoothRetract

namespace RetractChart

variable (a b : RetractChart X)

abbrev source : Set X := a.chart.source

abbrev coord : X→a.Y := a.chart

abbrev invCoord : a.Y→X := a.chart.symm

def Compatible := ∀x ∈ a.source∩b.source, SmoothAt (b.coord∘a.invCoord) (a.coord x)

def IsSmooth [SmoothRetract X] := ∀x ∈ a.source, SmoothInverseAt a.coord a.invCoord x

lemma compatible_self (a : RetractChart X) : Compatible a a :=
 fun _ m => (SmoothAt.id _).congr (a.chart.symm.eventually_left_inverse (a.chart.map_source m.1))

/-- Embedding data for the construction of a smooth retraction. -/
structure AdaptedEmbeddingAt (p : X→E) (a : RetractChart X) (x : X) : Prop where
 smooth_comp : SmoothAt (p∘a.invCoord) (a.coord x)
 exists_inverse : ∃q : E→a.Y, SmoothAt q (p x) ∧ q∘p=ᶠ[𝓝 x] a.coord

lemma AdaptedEmbeddingAt.retractsAt {a : RetractChart X} {p : X→E} {x : X}
    (m : x ∈ a.source)
    (h : AdaptedEmbeddingAt p a x) : ∃g, RetractsAt p g x := by
 obtain ⟨q, d, t⟩ := h.exists_inverse
 refine ⟨a.invCoord∘q, (t.fun_comp _).trans (a.chart.eventually_left_inverse m),
     d.compWith (g := p∘a.invCoord) ?_⟩
 rw[show q (p x) = a.coord x from t.eq_of_nhds]
 exact h.smooth_comp

/-- Realize given embedding. -/
theorem smoothRetract_of_embedding [CompactSpace X] (A : Set (RetractChart X))
    (h : ∀x : X, ∃a ∈ A, x ∈ a.source)
    {p : X→E}
    (d : IsEmbedding p)
    (u : ∀a ∈ A, ∀x ∈ a.source, AdaptedEmbeddingAt p a x) :
    ∃_g : SmoothRetract X, ∀a ∈ A, IsSmooth a := by
 choose r s using fun _h : Nonempty X => RetractsAt.exists_global d fun x =>
    let ⟨a, k, w⟩ := h x
    (u a k x w).retractsAt w
 let G : SmoothRetract X := {
    Ambient := E
    embed := p
    retract := fun [_] => r ‹_›
    retract_embed := fun x => (s ⟨x⟩ x).retract_apply
    isEmbedding := d
    smooth_retraction := fun x => smoothAt_euclidean_iff.1 (s ⟨x⟩ x).smooth }
 refine ⟨G, fun a k x j => ?_⟩
 let := G
 obtain ⟨q, f, l⟩ := (u a k x j).exists_inverse
 exact ⟨⟨SmoothAt.congr ((SmoothAt.embed x).compWith f) l.symm, SmoothAt.of_embed_comp
       (u a k x j).smooth_comp,
     a.chart.eventually_left_inverse j⟩,
     a.chart.symm.eventually_left_inverse (a.chart.map_source j)⟩

end RetractChart

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X ι : Type} [TopologicalSpace X]

section Pi
variable [SmoothRetract X] [Fintype ι]
 {D : ι→Type} [∀i, NormedAddCommGroup (D i)] [∀i, NormedSpace ℝ (D i)] [∀i,
     FiniteDimensional ℝ (D i)]

lemma SmoothAt.pi {f : X→∀i, D i} {x : X} (d : ∀i, SmoothAt (fun y => f y i) x) : SmoothAt f x := by
 have : Nonempty X := ⟨x⟩
 unfold SmoothAt SmoothNear at *
 simp_rw [ambientMap_eq] at *
 exact (eventually_all.mpr d).mono fun _ g => contDiffAt_pi.2 g

lemma SmoothAt.eval (x : (i : ι)→D i) (i : ι) : SmoothAt (fun y => y i) x :=
  SmoothAt.lin (ContinuousLinearMap.proj (R := ℝ) (φ := D) i) x

end Pi

namespace RetractChart
variable {A : Set (RetractChart X)}

structure ChartLocalization (u : RetractChart X) where
 localization : X→ℝ×Ambient u.Y
 domain : Set X
 isOpen : IsOpen domain
 subset_source : domain ⊆ u.source
 eq_coord : ∀x ∈ domain, localization x = (1, embed (u.coord x))
 eq_of_eq : ∀x ∈ domain, ∀y, localization x = localization y→x = y
 smooth : ∀b : RetractChart X, Compatible b u→∀x ∈ b.source, SmoothAt (localization∘b.invCoord) (b.coord x)

lemma exists_localization [T2Space X] (a : RetractChart X) (x : X) (w : x ∈ a.source) :
    ∃g : ChartLocalization a, x ∈ g.domain := by
 classical
 let e := a.chart
 obtain ⟨b, d, n, t⟩ := exists_smoothCutoff (isCompact_singleton (x := e x))
      (by rintro _ rfl; exact e.open_target.eventually_mem (e.map_source w))
 let o (y : X) : ℝ×Ambient a.Y :=
    if y ∈ e.source then (b (e y), b (e y) • embed (e y)) else 0
 let V:=interior (e.source∩{y|b (e y)=1})
 have p(y)(m : y ∈ V) : o y = (1, embed (e y)) := by
    obtain ⟨h,l⟩:=interior_subset (s:=e.source ∩{y|b (e y)=1}) m
    change b (e y) = 1 at l;simp[o, h, l]
 refine ⟨⟨o, V, isOpen_interior, interior_subset.trans inter_subset_left, p, ?_, ?_⟩, ?_⟩
 · intro y h z E
   rw[p y h] at E
   dsimp [o] at E
   split_ifs at E with r
   · obtain ⟨u, i⟩ := Prod.mk.inj E
     rw[←u, one_smul] at i
     exact e.injOn (interior_subset h).1 r (SmoothRetract.isEmbedding.injective i)
   · exact False.elim (one_ne_zero (α := ℝ) (congrArg Prod.fst E))
 · intro c h y m
   have tcm : Tendsto c.invCoord (𝓝 (c.coord y)) (𝓝 y) := by
      conv => rhs; rw[←c.chart.left_inv m]
      exact c.chart.continuousAt_symm (c.chart.map_source m)
   by_cases l : y ∈ e.source
   · let r(z : a.Y) := (b z, b z • embed z)
     have H : SmoothAt (e∘c.invCoord) (c.coord y) := h y ⟨m, l⟩
     have q : SmoothAt r ((e ∘ c.invCoord) (c.coord y)):=by have :=d.smoothAt ((e ∘ c.invCoord) (c.coord y)); unfold r;fun_prop
     refine (H.compWith q).congr ?_
     filter_upwards[tcm.eventually (e.open_source.eventually_mem l)] with _ u
     exact ite_eq_left u
   let D := e.symm '' tsupport b
   have i : IsClosed D :=
     (d.compactSupport.image_of_continuousOn (e.continuousOn_symm.mono (fun x => t x))).isClosed
   have m:y∉D:=by rintro ⟨z,u,h⟩;exact l (h ▸ e.map_target (t _ u))
   apply (SmoothAt.away _ 0).congr
   filter_upwards[tcm.eventually (i.isOpen_compl.eventually_mem m)] with z u
   by_cases v : c.invCoord z ∈ e.source
   · have N : e (c.invCoord z) ∉ tsupport b := fun S => u ⟨_, S, e.left_inv v⟩
     simp[o, v, image_eq_zero_of_notMem_tsupport N]
   exact ite_eq_right v
 · rw[nhdsSet_singleton] at n
   exact mem_interior_iff_mem_nhds.2 (inter_mem (e.open_source.mem_nhds w)
       ((e.continuousAt w).eventually n))

variable [CompactSpace X] [T2Space X]

/-- Compact assembly. -/
lemma smoothRetract_of_compatible (A : Set (RetractChart X)) (cov : ∀x : X, ∃a ∈ A, x ∈ a.source)
    (c : ∀a ∈ A, ∀b ∈ A, Compatible a b) :
    ∃_g : SmoothRetract X, ∀a ∈ A, IsSmooth a := by
 classical
 choose s sA ws using cov
 choose g t using fun x => exists_localization (s x) x (ws x)
 obtain ⟨I, h⟩ := isCompact_univ.elim_finite_subcover _ (fun x => (g x).isOpen)
    fun x _ => mem_iUnion.mpr ⟨x, t x⟩
 have u(x) : ∃i : I, x ∈ (g i).domain :=
    let ⟨y, o, r⟩ := mem_iUnion₂.mp (h (mem_univ x))
    ⟨⟨y, o⟩, r⟩
 let D (i : I) := ℝ × Ambient (s i.val).Y
 let p (x : X) (i : I) : D i := (g i).localization x
 have T(a)(m : a ∈ A)(x)(l : x ∈ a.source) :
    SmoothAt (p∘a.invCoord) (a.coord x) := by
    refine SmoothAt.pi (fun i => (g i.val).smooth a (c a m _ (sA i.val)) x l)

 have ct : Continuous p := by
   rw[continuous_iff_continuousAt]
   intro x
   apply ((T _ (sA x) x (ws x)).cont.comp ((s x).chart.continuousAt (ws x))).congr
   exact (EventuallyEq.fun_comp ((s x).chart.eventually_left_inverse (ws x)) p)
 have inj : Injective p := by
   intro x y e
   obtain ⟨i, d⟩ := u x
   exact (g _).eq_of_eq x d y (congrFun e i)
 refine smoothRetract_of_embedding A (fun x => ⟨_, sA x, ws x⟩)
   (ct.isClosedEmbedding inj |>.isEmbedding) ?_
 intro a m x l
 refine ⟨T a m x l, ?_⟩
 obtain ⟨i, d⟩ := u x
 let b := s i.val
 have : Nonempty b.Y := ⟨b.coord x⟩
 let proj (z : ∀i, D i) := (z i).2
 let q : (∀i, D i)→b.Y := retract ∘ proj
 have o : q ∘ p=ᶠ[𝓝 x] b.coord := by
   filter_upwards [(g _).isOpen.eventually_mem d] with y h
   exact (congrArg (retract (X := b.Y) ∘ Prod.snd) ((g i.val).eq_coord _ h)).trans
     (SmoothRetract.retract_embed _)
 have S : SmoothAt q (p x) :=
   ((SmoothAt.eval (p x) i).compWith (SmoothAt.snd _)).compWith (by
     change SmoothAt retract (( (g i.val).localization x).2)
     rw[(g i.val).eq_coord x d]; exact SmoothAt.retract _)

 have l' : x ∈ b.source := (g i.val).subset_source d
 have y := c _ (sA i.val) a m x ⟨l', l⟩
 rw[←o.eq_of_nhds] at y
 refine ⟨(a.coord∘b.invCoord)∘q, S.compWith y, (o.fun_comp (a.coord ∘ b.invCoord)).trans ?_⟩
 exact EventuallyEq.fun_comp (b.chart.eventually_left_inverse l') a.coord

end RetractChart

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

def manifoldChart (x : X) : RetractChart X :=
 RetractChart.mk E {
   toPartialEquiv := extChartAt I x
   open_source := isOpen_extChartAt_source _
   open_target := isOpen_extChartAt_target _
   continuousOn_toFun := continuousOn_extChartAt _
   continuousOn_invFun := continuousOn_extChartAt_symm _ }

theorem smoothRetract_of_manifold [CompactSpace X] [T2Space X] [IsManifold I ∞ X] :
  ∃ _g : SmoothRetract X, HasDimension X (finrank ℝ E) ∧ ∀ x : X, (manifoldChart I x).IsSmooth := by
 have m (x : X) : x ∈ (manifoldChart I x).source := mem_extChartAt_source (I := I) x
 let A : Set (RetractChart X) := range (manifoldChart I)
 have c (x y : X) : (manifoldChart I x).Compatible (manifoldChart I y) := by
   intro z h
   let L := (manifoldChart I x).chart.symm.trans (manifoldChart I y).chart
   have v : (manifoldChart I x).coord z ∈ L.source :=
     ⟨(extChartAt I x).map_source h.1, by
       change (extChartAt I x).symm (extChartAt I x z) ∈ (extChartAt I y).source
       rw [(extChartAt I x).left_inv h.1];exact h.2⟩
   exact SmoothAt.of_contDiffOn (E := E) (F := E) (contDiffOn_ext_coord_change (I := I) y x)
     (L.open_source.mem_nhds v)

 obtain ⟨g, h⟩ := RetractChart.smoothRetract_of_compatible A (fun x => ⟨_, mem_range_self _, m x⟩)
   (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩;exact c x y)
 have t (x : X) := h (manifoldChart I x) (mem_range_self _)
 refine ⟨g, fun x => ?_, t⟩
 exact ((t x _ (m x)).regularAt.dim_eq).trans (localDim_low (E := E) _)

end

end OAI.Geometry.DifferentialTopology

/-! Construct a compact smooth retract from coordinate patches. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

structure AtlasPatch (Y : Type) where
  X : Type
  [top : TopologicalSpace X]
  [smoothRetract : @SmoothRetract X top]
  f : X → Y
  U : Set X
  C : Set X

attribute [instance] AtlasPatch.top AtlasPatch.smoothRetract

abbrev atlasPatch {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
    {Y : Type} (f : X → Y) (U C : Set X) : AtlasPatch Y :=
  ⟨X, f, U, C⟩

variable {Y : Type}
namespace AtlasPatch

structure Valid (a : AtlasPatch Y) : Prop where
  isOpen : IsOpen a.U
  compact : IsCompact a.C
  sub : a.C ⊆ a.U
  inj : InjOn a.f a.U

structure Compatible (a b : AtlasPatch Y) : Prop where
  transition : ∀ x ∈ a.U, ∀ y ∈ b.U, a.f x = b.f y →
    ∃ h : a.X → b.X, h x = y ∧ DifferentialTopology.RegularAt h x ∧ b.f ∘ h =ᶠ[𝓝 x] a.f
  separated : ∀ x ∈ a.U, ∀ y ∈ b.U,
    (∃ᶠ z in 𝓝 (x, y), a.f z.1 = b.f z.2) → a.f x = b.f y

lemma Compatible.swap {a b : AtlasPatch Y} (p : Compatible a b) : Compatible b a := by
  constructor
  · intro y r x q e
    obtain ⟨g, rfl, t, u⟩ := p.transition x q y r e.symm
    obtain ⟨h, w⟩ := t.smoothInverseAt
    refine ⟨h, w.left_apply, w.flip.regularAt, ?_⟩
    exact ((w.left_apply.symm ▸ u).comp_tendsto w.smooth_inverse.cont.tendsto).symm.trans
      (w.right.fun_comp b.f)
  intro y r x q t
  exact (p.separated x q y r ((continuous_swap.tendsto (y, x)).frequently
    (t.mono fun _ e => e.symm))).symm

lemma compatible_self (a : AtlasPatch Y) (q : Valid a) : Compatible a a :=
  ⟨fun _ u _ v e => ⟨id, q.inj u v e, (SmoothInverseAt.id _).regularAt, EventuallyEq.rfl⟩, by
    intro x u y v t
    congr 1
    refine tendsto_nhds_unique_of_frequently_eq (continuous_fst.tendsto (x, y))
      (continuous_snd.tendsto (x, y)) ?_
    exact ((t.and_eventually ((q.isOpen.prod q.isOpen).eventually_mem ⟨u, v⟩))).mono fun _ e =>
      q.inj e.2.1 e.2.2 e.1⟩

lemma compatible_disj {a b : AtlasPatch Y} (o : IsOpen a.U) (p : IsOpen b.U)
    (w : ∀ x ∈ a.U, ∀ y ∈ b.U, a.f x ≠ b.f y) : Compatible a b :=
  ⟨fun x u y v e => (w x u y v e).elim, fun _ u _ v t => by
    obtain ⟨_, e, i⟩ := (t.and_eventually ((o.prod p).eventually_mem ⟨u, v⟩)).exists
    exact (w _ i.1 _ i.2 e).elim⟩

variable {I : Type} [Finite I]

structure Atlas (d : I → AtlasPatch Y) : Prop where
  valid : ∀ i, Valid (d i)
  compatible : ∀ i j, Compatible (d i) (d j)
  cover : ∀ y : Y, ∃ i, y ∈ (d i).f '' (d i).C

variable {d : I → AtlasPatch Y}

abbrev Atlas.topology (p : Atlas d) : TopologicalSpace Y where
  IsOpen s := ∀ i, IsOpen ((d i).U ∩ (d i).f ⁻¹' s)
  isOpen_univ := by simpa using fun i => (p.valid i).isOpen
  isOpen_inter s t v w i := by
    have a := (v i).inter (w i)
    convert a using 1
    exact Set.ext fun _ => ⟨fun z => ⟨⟨z.1, z.2.1⟩, z.1, z.2.2⟩,
      fun z => ⟨z.1.1, z.1.2, z.2.2⟩⟩
  isOpen_sUnion s h i := by
    simp only [preimage_sUnion, inter_iUnion]
    exact isOpen_iUnion fun t => isOpen_iUnion fun m => h t m i

theorem Atlas.exists_smoothRetract (p : Atlas d) :
    ∃ _ : TopologicalSpace Y, ∃ _ : CompactSpace Y, ∃ _ : SmoothRetract Y,
      ∀ i, InjectiveRegularOn (d i).f (d i).U := by
  let := p.topology
  have cont (i) : ContinuousOn (d i).f (d i).U :=
    (continuousOn_open_iff (p.valid i).isOpen).mpr fun _ h => h i
  have : CompactSpace Y := by
    apply isCompact_univ_iff.mp
    rw [show (univ : Set Y) = ⋃ i, (d i).f '' (d i).C from Set.ext fun y =>
         ⟨fun _ => mem_iUnion.mpr (p.cover y), fun _ => mem_univ _⟩]
    exact isCompact_iUnion fun i =>
        (p.valid i).compact.image_of_continuousOn ((cont i).mono (p.valid i).sub)
  have op (i) (S : Set (d i).X) (o : IsOpen S) (m : S ⊆ (d i).U) :
      IsOpen ((d i).f '' S) := by
    intro j
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨t, y, v, e⟩
    obtain ⟨g, rfl, r, w⟩ := (p.compatible j i).transition x t y (m v) e.symm
    exact (((p.valid j).isOpen.eventually_mem t).and
      ((r.smoothAt.cont.eventually (o.eventually_mem v)).and w)).mono fun z b =>
          ⟨b.1, g z, b.2.1, b.2.2⟩
  have : T2Space Y := by
    constructor
    intro x y n
    obtain ⟨i, x, u, rfl⟩ := p.cover x
    obtain ⟨j, y, v, rfl⟩ := p.cover y
    have b := not_frequently.mp
       (mt ((p.compatible i j).separated x ((p.valid i).sub u) y ((p.valid j).sub v)) n)
    rw [nhds_prod_eq] at b
    obtain ⟨A, o, B, a, r⟩ := mem_prod_iff.mp b
    obtain ⟨U, e, t, q⟩ := mem_nhds_iff.mp
      (inter_mem o ((p.valid i).isOpen.mem_nhds ((p.valid i).sub u)))
    obtain ⟨V, h, l, d⟩ := mem_nhds_iff.mp
      (inter_mem a ((p.valid j).isOpen.mem_nhds ((p.valid j).sub v)))
    refine ⟨_, _, op i U t (e.trans inter_subset_right), op j V l (h.trans inter_subset_right),
           mem_image_of_mem _ q, mem_image_of_mem _ d, disjoint_left.mpr ?_⟩
    rintro _ ⟨z, u, rfl⟩ ⟨w, v, f⟩
    exact r (a := (z, w)) ⟨(e u).1, (h v).1⟩ f.symm
  let G := {i : I // Nonempty (d i).X}
  have a (j : G) :
      ∃ e : OpenPartialHomeomorph (d j.val).X Y,
      e.source = (d j.val).U ∧ ⇑e = (d j.val).f := by
    let i := j.val
    have := j.prop
    refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((p.valid i).inj.toPartialEquiv _ _) (cont i) ?_ (p.valid i).isOpen, rfl, rfl⟩
    intro s b
    change IsOpen (((d i).f ∘ (Subtype.val : (d i).U→_)) '' s)
    erw [Set.image_comp]
    exact op i _ ((p.valid i).isOpen.isOpenMap_subtype_val _ b) (by
      rintro _ ⟨x, _, rfl⟩; exact x.prop)
  choose e o j using a
  let z (r : G) : RetractChart Y := ⟨_, (e r).symm⟩
  refine (RetractChart.smoothRetract_of_compatible (range z) ?cov ?clr).elim ?body
  case body =>
    intro g u
    let := g
    refine ⟨_, inferInstance, g, fun i => ⟨?_, (p.valid i).inj⟩⟩
    intro x t
    let r : G := ⟨i, ⟨x⟩⟩
    have m : x ∈ (e r).source := (o r).symm ▸ t
    have v := u _ (mem_range_self r) _ ((e r).map_source m)
    change SmoothInverseAt (⇑(e r).symm) (⇑(e r)) (e r x) at v
    have h := v.flip.regularAt
    rw [(e r).left_inv m, j] at h
    exact h
  · intro x
    obtain ⟨i, t, v, rfl⟩ := p.cover x
    let r : G := ⟨i, ⟨t⟩⟩
    refine ⟨_, mem_range_self r, ?_⟩
    show (d r.val).f t ∈ (e r).target
    rw [← (e r).image_source_eq_target, o, j]
    exact mem_image_of_mem _ ((p.valid i).sub v)
  · rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ x ⟨(r : x ∈ (e i).target), (s : x ∈ (e k).target)⟩
    have m (n : G) (t : x ∈ (e n).target) := (o n ▸ (e n).map_target t :
      (e n).symm x ∈ (d n.val).U)
    obtain ⟨h, f, g, v⟩ :=
      (p.compatible i k).transition _ (m i r) _ (m k s) (by rw [← j,← j,(e i).right_inv r,
        (e k).right_inv s])
    apply SmoothAt.congr g.smoothAt
    rw [← j, ← j] at v
    exact ((g.smoothAt.cont.eventually ((e k).open_source.eventually_mem
        (show h ((e i).symm x) ∈ _ by rw[f];exact (e k).map_target s))).and v).mono
         fun z w => show (e k).symm (e i z) = h z from
           (congr_arg _ w.2.symm).trans ((e k).left_inv w.1)

end AtlasPatch

end

end OAI.Geometry.DifferentialTopology
