import OAI.Geometry.ExoticSphere.Diagram.CrossingPatch
import OAI.Geometry.Skein.FramedFamily.AngularVelocity

/-!
A transverse double point has crossing coordinates. Resolving such points gives induction on
diagrams in general position.
-/

/-! Each regular double point gives a crossing in coordinates. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Manifold.Surface (smoothCircle)
open Skein.TangleCategory

variable {A : OpenManifold 2} {Z : OpenManifold 1}

def Transverse (A : OpenManifold 2) (f g : ℝ → A.X) (x y : ℝ) : Prop :=
  ∀ v, ∃ a b, derivAt R A f x a - derivAt R A g y b = v

lemma either_positive {n : ℕ} {A B : OpenManifold n} (o : Orientation.Field A)
    (e : Orientation.Field B) {f x}
    (h : LocalDiffeoAt A B f x) :
    Manifold.Orientation.PreservesOrientationAt o e f x ∨
      Manifold.Orientation.PreservesOrientationAt o e.neg f x := by
  rcases Orientation.eq_or_eq_neg (map (AtlasOrientation.derivativeEquiv h) n (o.field x)) (e.field (f x))
    (by simp [B.atlas.dim]) with a|a
  · exact Or.inl ⟨h, a⟩
  · exact Or.inr ⟨h, a⟩

lemma swap_xy :
    Manifold.Orientation.PreservesOrientation planeOrientation planeOrientation.neg Prod.swap := by
  have h :=
    Manifold.Orientation.positive_swap Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation
  dsimp only at h
  rw [ite_eq_right (by simp)] at h
  exact h.neg

section Axes
variable {f g : ℝ → A.X} {x y : ℝ}

lemma here_of_transverse (h : Transverse A f g x y)
    {G : Base → A.X} {z : Base} (G' : SmoothAt floorPlane A G z)
    {a b : ℝ → Base} (ha : SmoothAt R floorPlane a x) (hb : SmoothAt R floorPlane b y)
    (ax : a x = z) (by' : b y = z)
    (ea : G ∘ a =ᶠ[𝓝 x] f) (eb : G ∘ b =ᶠ[𝓝 y] g) :
    LocalDiffeoAt floorPlane A G z := by
  refine G'.localDiffeoAt_inj ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (derivAt floorPlane A G z).toLinearMap)
    (floorPlane.atlas.dim.trans A.atlas.dim.symm)).mpr ?_) rfl
  intro v
  obtain ⟨s, t, rfl⟩ := h v
  have ax' : SmoothAt floorPlane A G (a x) := ax ▸ G'
  have by'' : SmoothAt floorPlane A G (b y) := by' ▸ G'
  refine ⟨derivAt R floorPlane a x s - derivAt R floorPlane b y t, ?_⟩
  erw [← d_congr (A := R) (B := A) ea, ← d_congr (A := R) (B := A) eb, ax'.d_comp ha,
      by''.d_comp hb, ax, by', map_sub]
  rfl

private lemma cross_raw (h : Transverse A f g x y)
    (hf : SmoothAt R A f x) (hg : SmoothAt R A g y) (e : f x = g y) :
    ∃ G : Base → A.X, LocalDiffeoAt floorPlane A G (0 : Base) ∧
      (∀ᶠ t : ℝ in 𝓝 0, G (t, -t) = f (x+t)) ∧ (∀ᶠ t : ℝ in 𝓝 0, G (t, t) = g (y+t)) := by
  obtain ⟨c, hc⟩ : ∃ c : PartialDiffeo A (Skein.TangleCategory.Euclidean 2), f x ∈ c.source :=
    A.atlas.exists_euclidean_chart (f x)
  have gc := e ▸ hc
  let r (u : Base) := x + (u.1 - u.2)*(2⁻¹ : ℝ)
  let s (u : Base) := y + (u.1 + u.2)*(2⁻¹ : ℝ)
  have rx : r 0 = x := by simp [r]
  have sy : s 0 = y := by simp [s]
  have k : SmoothAt floorPlane R r (0 : Base) :=
    (smoothAt_const (B := R) x).add ((smoothAt_fst.sub smoothAt_snd).mul (smoothAt_const (B := R) _))
  have l : SmoothAt floorPlane R s (0 : Base) :=
    (smoothAt_const (B := R) y).add ((smoothAt_fst.add smoothAt_snd).mul (smoothAt_const (B := R) _))
  let H := fun u => c (f (r u)) + c (g (s u)) - c (f x)
  have hz : H 0 = c (f x) := by simp [H,rx,sy,e]

  have F : SmoothAt floorPlane (Skein.TangleCategory.Euclidean 2) ((c ∘ f) ∘ r) (0 : Base) :=
    k.comp_smoothMap (by rw [rx]; exact hf.comp_smoothMap (localDiffeoAt_partialDiffeo c hc).smoothAt)
  have F' : SmoothAt floorPlane (Skein.TangleCategory.Euclidean 2) ((c ∘ g) ∘ s) (0 : Base) :=
    l.comp_smoothMap (by rw [sy]; exact hg.comp_smoothMap (localDiffeoAt_partialDiffeo c gc).smoothAt)
  have H' : SmoothAt floorPlane (Skein.TangleCategory.Euclidean 2) H (0 : Base) :=
    (F.add F').sub (smoothAt_const (B := Skein.TangleCategory.Euclidean 2) _)
  let G := c.symm ∘ H
  have G' : SmoothAt floorPlane A G (0 : Base) :=
    H'.comp_smoothMap (localDiffeoAt_partialDiffeo c.symm (hz ▸ c.map_source hc)).smoothAt
  let a : ℝ → Base := fun t => (t-x, -(t-x))
  let b : ℝ → Base := fun t => (t-y, t-y)
  have ea : G ∘ a =ᶠ[𝓝 x] f := by
    filter_upwards [hf.continuous.eventually (c.open_source.mem_nhds hc)] with t m
    have A : r (a t) = t := by dsimp [r,a]; ring
    have B : s (a t) = y := by dsimp [s,a]; ring
    simpa only [G, H, comp_apply, A, B, e, add_sub_cancel_right] using! c.left_inv m
  have eb : G ∘ b =ᶠ[𝓝 y] g := by
    filter_upwards [hg.continuous.eventually (c.open_source.mem_nhds gc)] with t m
    have A : r (b t) = x := by dsimp [r,b]; ring
    have B : s (b t) = t := by dsimp [s,b]; ring
    simpa only [G, H, comp_apply, A, B, add_sub_cancel_left] using! c.left_inv m

  have sub (z : ℝ) : SmoothAt R R (fun t : ℝ => t-z) z :=
    smoothAt_id.sub (smoothAt_const (B := R) _)
  have add (z : ℝ) : Tendsto (fun t : ℝ => z+t) (𝓝 0) (𝓝 z) := by
    simpa only [add_zero] using! (tendsto_const_nhds (x := z)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  refine ⟨G, here_of_transverse h G' ((sub x).pair (sub x).neg) ((sub y).pair (sub y))
    (by simp) (by simp) ea eb,?_,?_⟩
  · simpa only [a, comp_apply, add_sub_cancel_left] using (add x).eventually ea
  · simpa only [b, comp_apply, add_sub_cancel_left] using (add y).eventually eb

lemma cross_axes (o : Orientation.Field A) (h : Transverse A f g x y)
    (hf : SmoothAt R A f x) (hg : SmoothAt R A g y) (e : f x = g y) :
    ∃ (G : Base → A.X) (p q : ℝ → ℝ), Manifold.Orientation.PreservesOrientationAt planeOrientation o
      G (0 : Base) ∧
      LocalDiffeoAt R R p (0 : ℝ) ∧ LocalDiffeoAt R R q (0 : ℝ) ∧ p 0 = x ∧ q 0 = y ∧
      (∀ᶠ t : ℝ in 𝓝 0, G (t, -t) = f (p t)) ∧ (∀ᶠ t : ℝ in 𝓝 0, G (t, t) = g (q t)) := by
  obtain ⟨G, k, a, b⟩ := cross_raw h hf hg e
  have r (z t : ℝ) : LocalDiffeoAt R R (fun s : ℝ => z+s) t :=
    (Manifold.Orientation.positive_real_add z).regular t
  rcases either_positive planeOrientation o k with pos|neg
  · exact ⟨G, _, _, pos, r x 0, r y 0, add_zero _, add_zero _, a, b⟩
  have flip :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation.neg (fun x : ℝ => (-x : ℝ)) :=
    Manifold.Orientation.negative_real contDiff_id.neg (fun x => by simp)
  refine ⟨_, _, _, (swap_xy.pointwise _).comp neg.negL,
    (r x _).comp (flip.regular (0:ℝ)),r y 0,by simp,add_zero _,?_,b⟩
  have z : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  simpa only [neg_neg] using! z.eventually a

end Axes

lemma compact_fiber {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} {f : X → Y} {y : Y} {P : X → Prop}
    (k : IsCompact s) (cf : ContinuousOn f s)
    (h : ∀ x ∈ s, f x = y → ∀ᶠ z in 𝓝[s] x, P z) :
    ∀ᶠ u in 𝓝 y, ∀ x ∈ s, f x = u → P x := by
  let v := interior {x | x ∈ s → P x}
  have a : y ∉ f '' (s \ v) := by
    rintro ⟨x, ⟨m, n⟩, e⟩
    exact n (mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp (h x m e)))
  have c : IsClosed (f '' (s \ v)) :=
    ((k.diff isOpen_interior).image_of_continuousOn (cf.mono sdiff_subset)).isClosed
  filter_upwards [c.isOpen_compl.eventually_mem a] with u n
  intro x m e
  have xv : x ∈ v := by
    by_contra l; exact n ⟨_, ⟨m, l⟩, e⟩
  exact interior_subset xv m

structure RegularArc (A : OpenManifold 2) (Z : OpenManifold 1) (s : Set (A.X × Z.X))
    (f : ℝ → A.X × Z.X) (t : ℝ) : Prop where
  smooth : SmoothAt R (A.prod Z) f t
  traces : _root_.Filter.map f (𝓝 t) = 𝓝[s] (f t)

def DoublePoints (A : OpenManifold 2) (Z : OpenManifold 1) (s : Set (A.X × Z.X)) : Set A.X :=
  {x | ∃ z w, (x,z) ∈ s ∧ (x,w) ∈ s ∧ z ≠ w}

structure GenericProjection (A : OpenManifold 2) (Z : OpenManifold 1) (s : Set (A.X × Z.X)) :
    Prop extends CompactDiagram A Z s where
  pair : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x ≠ y →
    ∃ f g a b, RegularArc A Z s f a ∧ RegularArc A Z s g b ∧ f a = x ∧ g b = y ∧
      Transverse A (Prod.fst ∘ f) (Prod.fst ∘ g) a b
  no_triple : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x ≠ y → ∀ z ∈ s, z.1 = x.1 → z = x ∨ z = y

variable {o : Orientation.Field A} {e : Orientation.Field Z} {b : VerticalVelocity Z}
  {u : Set A.X} {v : Set Z.X} {s : Set (A.X × Z.X)} {L : Interval}

lemma RegularArc.over_axis {f t} (h : RegularArc A Z s f t)
    {p : ℝ → ℝ} (hp : LocalDiffeoAt R R p (0 : ℝ)) (pt : p 0 = t)
    {line : ℝ → A.X} (view : ∀ᶠ x in 𝓝 0, line x = (f (p x)).1)
    {l w} (ruler : LocalDiffeoAt R Z l w) (lw : l w = (f t).2) :
    ∃ k : ℝ → ℝ, SmoothAt R R k (0 : ℝ) ∧ k 0 = w ∧
      map (fun x => (line x, l (k x))) (𝓝 0) = 𝓝[s] (f t) := by
  subst t
  refine ⟨ruler.inv ∘ ((Prod.snd ∘ f) ∘ p),
    (hp.smoothAt.comp_smoothMap h.smooth.snd).comp_smoothMap (by rw [comp_apply, ← lw]; exact ruler.localDiffeoAt_inv.smoothAt),
    (congrArg ruler.inv lw.symm).trans ruler.at_inv, ?_⟩
  rw [← h.traces, ← hp.map, map_map]
  apply Filter.map_congr
  have a := (hp.smoothAt.comp_smoothMap h.smooth.snd).continuous
  filter_upwards [view, a.eventually (lw ▸ ruler.right)] with x b c using Prod.ext b c

private lemma crossing_germ [T2Space A.X] {z w : Z.X} {G : Base → A.X}
    (k : LocalDiffeoAt floorPlane A G (0 : Base)) (c : IsCompact s)
    (fiber : ∀ x ∈ s, x.1 = G 0 → x = (G 0, z) ∨ x = (G 0, w))
    {h : Bool → ℝ → ℝ} {l : ℝ → Z.X}
    («over» : _root_.Filter.map (fun t => (G (t, -t), l (h true t))) (𝓝 0) = 𝓝[s] (G 0, z))
    (under : _root_.Filter.map (fun t => (G (t, t), l (h false t))) (𝓝 0) = 𝓝[s] (G 0, w)) :
    ∀ᶠ x in 𝓝 (0 : Base), ∀ v, (G x, v) ∈ s ↔ ∃ y, LiftedDiagonals h x y ∧ l y = v := by
  let P (a : A.X × Z.X) := ∃ y, LiftedDiagonals h (k.inv a.1) y ∧ l y = a.2
  have a : Tendsto (fun t : ℝ => (t, -t)) (𝓝 0) (𝓝 (0 : Base)) := by
    simpa using! (tendsto_id.prodMk_nhds (tendsto_id (x := 𝓝 (0 : ℝ))).neg)
  have b : Tendsto (fun t : ℝ => (t, t)) (𝓝 0) (𝓝 (0 : Base)) :=
    tendsto_id.prodMk_nhds tendsto_id

  have q : ∀ᶠ u in 𝓝 (G 0), ∀ x ∈ s, x.1 = u → P x := by
    refine compact_fiber c continuous_fst.continuousOn ?_
    intro x m e
    rcases fiber x m e with rfl|rfl
    · rw [← «over», eventually_map]
      filter_upwards [a.eventually k.left] with t l
      dsimp only [P]
      dsimp only [Function.comp_apply, id_eq] at l
      rw [l]; exact ⟨_, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · rw [← under, eventually_map]
      filter_upwards [b.eventually k.left] with t l
      dsimp only [P]
      dsimp only [Function.comp_apply, id_eq] at l
      rw [l]; exact ⟨_, Or.inr ⟨rfl, rfl⟩, rfl⟩
  have r : ∀ᶠ t in 𝓝 (0 : ℝ), (G (t, -t), l (h true t)) ∈ s :=
    eventually_map.mp (by rw [«over»]; exact self_mem_nhdsWithin)
  have s' : ∀ᶠ t in 𝓝 (0 : ℝ), (G (t, t), l (h false t)) ∈ s :=
    eventually_map.mp (by rw [under]; exact self_mem_nhdsWithin)
  have d : Tendsto Prod.fst (𝓝 (0 : Base)) (𝓝 (0 : ℝ)) := continuous_fst.continuousAt
  filter_upwards [k.continuous.eventually q, k.left, d.eventually r, d.eventually s'] with x ok ax
    «over» under
  intro v
  constructor
  · intro m
    have o := ok _ m rfl
    dsimp only [comp_apply, id_eq] at ax
    dsimp only [P] at o
    erw [show k.inv (G x) = x from ax] at o
    exact o

  · rintro ⟨y,(⟨e,rfl⟩|⟨e,rfl⟩),rfl⟩
    · rwa [← e] at «over»
    · rw [show (x.1, x.1) = x from Prod.ext rfl e.symm] at under
      exact under

lemma GenericProjection.cross [T2Space A.X] (o : Orientation.Field A)
    (h : GenericProjection A Z s)
    {l} (ruler : HeightCoordinate e b v L l) {z w : ℝ} (lt : w < z) (hi : z ∈ L.op) (lo : w ∈ L.op)
    {x} (top : (x, l z) ∈ s) (bot : (x, l w) ∈ s) :
    ∃ G, OrientedChartGerm o e b v s G ∧ G 0 = x := by
  have ne : (x, l z) ≠ (x, l w) := fun a =>
    lt.ne' (ruler.inj (L.sub hi) (L.sub lo) (Prod.mk.inj a).2)
  obtain ⟨f, g, t, u, a, c, fx, gx, d⟩ := h.pair _ top _ bot rfl ne
  obtain ⟨G, p, q, k, hp, hq, pt, qu, fG, gG⟩ := cross_axes o d a.smooth.fst c.smooth.fst
    (by simp [fx, gx])
  have cx : G 0 = x := by simpa only [neg_zero,comp_apply,pt,fx] using! fG.self_of_nhds
  subst x
  obtain ⟨high, hs, hz, eq⟩ := a.over_axis hp pt fG
    (ruler.positive _ (L.sub hi)).regular (by rw [fx])
  obtain ⟨low, ls, lw, eq'⟩ := c.over_axis hq qu gG
    (ruler.positive _ (L.sub lo)).regular (by rw [gx])

  rw [fx] at eq
  rw [gx] at eq'
  subst z; subst w
  refine ⟨G, ⟨k, L, l, ruler, (fun i => if i then high else low),
    (by rintro (_|_); exact ls; exact hs),lt,(by rintro (_|_); exact lo; exact hi),?_⟩,rfl⟩
  exact crossing_germ k.regular h.compact (h.no_triple _ top _ bot rfl ne) eq eq'

def Measured (e : Orientation.Field Z) (b : VerticalVelocity Z) (v : Set Z.X) : Prop :=
  ∀ z ∈ v, ∀ w ∈ v, ∃ L l, HeightCoordinate e b v L l ∧ z ∈ l '' L.op ∧ w ∈ l '' L.op

lemma GenericProjection.exists_chart_germ [T2Space A.X] (o : Orientation.Field A)
    (h : GenericProjection A Z s) (sub : s ⊆ u ×ˢ v) (k : Measured e b v) {x}
    (m : x ∈ DoublePoints A Z s) : ∃ G, OrientedChartGerm o e b v s G ∧ G 0 = x := by
  obtain ⟨z, w, a, c, ne⟩ := m
  obtain ⟨L, l, r, ⟨z, d, rfl⟩, w, g, rfl⟩ := k z (sub a).2 w (sub c).2
  rcases lt_trichotomy w z with lt|rfl|lt
  · exact h.cross o r lt d g a c
  · exact (ne rfl).elim
  · exact h.cross o r lt g d c a

lemma diag_zero (x : Base) (c : x.2 = -x.1) (d : x.2 = x.1) : x = 0 :=
  Prod.ext (by simp; linarith) (by simp; linarith)

lemma OrientedChartGerm.isolate {G} (h : OrientedChartGerm o e b v s G) :
    ∀ᶠ x in 𝓝 (G 0), x ∈ DoublePoints A Z s → x = G 0 := by
  obtain ⟨k, _, l, _, t, _, _, _, a⟩ := h
  rw [← LocalDiffeoAt.map k.regular, eventually_map]
  filter_upwards [a] with x see
  rintro ⟨z, w, m, n, ne⟩
  obtain ⟨_, m', rfl⟩ := (see z).mp m
  obtain ⟨_, n', rfl⟩ := (see w).mp n
  congr 1
  rcases m' with ⟨c,rfl⟩|⟨c,rfl⟩ <;> rcases n' with ⟨d,rfl⟩|⟨d,rfl⟩
  · exact (ne rfl).elim
  · exact diag_zero x c d
  · exact diag_zero x d c
  · exact (ne rfl).elim

lemma Reads.retract {x} (h : Reads A Z s x) :
    ∃ f : A.X → Z.X, ∀ᶠ y in 𝓝[s] x, f y.1 = y.2 := by
  obtain ⟨g, t, rfl, _, i, m⟩ := h
  obtain ⟨p, _, q⟩ := i.ret
  refine ⟨(Prod.snd ∘ g) ∘ p, ?_⟩
  rw [← m, eventually_map]
  exact q.mono fun _ eq => congrArg (Prod.snd ∘ g) eq

lemma CompactDiagram.singleton [T2Space A.X] (h : CompactDiagram A Z s) {x} (m : x ∈ s)
    (ne : x.1 ∉ DoublePoints A Z s) :
    ∀ᶠ y in 𝓝 x.1, y ∉ DoublePoints A Z s := by
  obtain ⟨p, hp⟩ := (h.reads x m).retract
  have e : ∀ᶠ y in 𝓝 x.1, ∀ z ∈ s, z.1 = y → p z.1 = z.2 := by
    refine compact_fiber h.compact continuous_fst.continuousOn ?_
    intro z n e
    have eq : z = x := Prod.ext e (by
      by_contra d
      exact ne ⟨z.2,x.2,by rw [← e]; exact n,m,d⟩)
    exact eq ▸ hp
  filter_upwards [e] with y k
  rintro ⟨z, w, n, l, ne⟩
  exact ne ((k _ n rfl).symm.trans (k _ l rfl))

lemma doublePoints_sub : DoublePoints A Z s ⊆ Prod.fst '' s := by
  rintro _ ⟨_, _, m, _⟩
  exact ⟨_, m, rfl⟩

lemma GenericProjection.finite [T2Space A.X] (o : Orientation.Field A)
    (h : GenericProjection A Z s) (sub : s ⊆ u ×ˢ v) (k : Measured e b v) :
    (DoublePoints A Z s).Finite := by
  suffices (DoublePoints A Z s ∩ (Prod.fst '' s)).Finite by
    exact this.subset (subset_inter Subset.rfl doublePoints_sub)
  refine (h.compact.image continuous_fst).induction_on (by simp)
    (fun _ _ l f => f.subset (inter_subset_inter_right _ l)) ?_ ?_
  · intro _ _ a b
    rw [inter_union_distrib_left]
    exact a.union b
  rintro _ ⟨x, m, rfl⟩
  have a : ∀ᶠ y in 𝓝 x.1, y ∈ DoublePoints A Z s → y = x.1 := by
    by_cases l : x.1 ∈ DoublePoints A Z s

    · obtain ⟨_, t, q⟩ := h.exists_chart_germ o sub k l
      exact q ▸ t.isolate
    · exact (h.singleton m l).mono fun _ a n => (a n).elim
  exact ⟨_, nhdsWithin_le_nhds a, (finite_singleton _).subset (fun _ l => l.2 l.1)⟩

lemma GenericProjection.of_generic_projection [T2Space A.X] [T2Space Z.X] {t : Ribbon (A.prod Z)}
    {P}
    (h : GenericProjection A Z t.s) (sub : t.s ⊆ u ×ˢ v) (op : IsOpen u)
    (k : Measured e b v) (rules : GenerationRules (Manifold.Orientation.rightFirst o e) (u ×ˢ v) P)
    (leaf : ∀ s, ∀ h : CompactDiagram A Z s, s ⊆ u ×ˢ v → InjOn Prod.fst s →
        P (h.framedDiagram b)) :
    P t := by
  let D := DoublePoints A Z t.s
  let : Finite D := h.finite o sub k
  choose chart bead center using fun d : D => h.exists_chart_germ o sub k d.property
  have inj : Injective (fun d => chart d 0) := fun i j e =>
    Subtype.ext ((center i).symm.trans (e.trans (center j)))
  have loc (i) : chart i 0 ∈ u := by
    obtain ⟨x, m, hx⟩ := doublePoints_sub i.property
    rw [center, ← hx]
    exact (sub m).1

  obtain ⟨_, _, B, _⟩ := (h.crossingCover sub op chart inj loc bead (by
    intro x m y n e ne
    have d : x.1 ∈ D := ⟨x.2, y.2, m, by rwa [e], fun l => ne (Prod.ext e l)⟩
    exact ⟨⟨_, d⟩, center _⟩)).exists
  exact B.of_crossing_cover t rfl rules (fun j m => leaf _ (B.compactDiagram_tape j) (B.sub j)
      (B.leaf m))

lemma measured_real {v : Set ℝ} (op : IsOpen v) (interval : OrdConnected v) :
    Measured Manifold.Orientation.realOrientation normalizedCrossingVerticalVelocity v := by
  intro z m w n
  change ℝ at z w
  rcases le_total z w with l|l
  · obtain ⟨L, s, a, b⟩ := interval_inside op interval l m n
    exact ⟨_, _, HeightCoordinate.real s, ⟨_, a, rfl⟩, _, b, rfl⟩
  · obtain ⟨L, s, a, b⟩ := interval_inside op interval l n m
    exact ⟨_, _, HeightCoordinate.real s, ⟨_, b, rfl⟩, _, a, rfl⟩

def circleVerticalVelocity : VerticalVelocity smoothCircle :=
  ⟨angularVelocity, fun _ => velocityAlong_angularVelocity, angularVelocity_ne⟩

lemma measured_circle :
    Measured Manifold.Orientation.circleOrientation circleVerticalVelocity univ := by
  intro z _ w _
  obtain ⟨x, ⟨l, r⟩, rfl⟩ := spin_bij.surjOn (mem_univ z)
  obtain ⟨y, ⟨l', r'⟩, rfl⟩ := spin_bij.surjOn (mem_univ w)
  obtain ⟨a, al, ax⟩ := exists_between (lt_min l l')
  obtain ⟨d, dl, dr⟩ := exists_between (show 1 < a+1 by linarith)
  let L : Interval := ⟨a, d, ((lt_min_iff.mp ax).1.trans_le r).trans dl⟩
  have m : L.cl ⊆ Ico a (a+1) := fun _ m => ⟨m.1, m.2.trans_lt dr⟩
  exact ⟨L, spin,
    ⟨fun _ _ => spin_positive.pointwise _, (Manifold.PlanarIsotopy.spin_bijIco a).injOn.mono m,
      fun _ _ => mem_univ _, fun t _ => (angularVelocity_spin t).symm⟩,
    ⟨_, ⟨(lt_min_iff.mp ax).1, r.trans_lt dl⟩, rfl⟩,
    ⟨_, ⟨(lt_min_iff.mp ax).2, r'.trans_lt dl⟩, rfl⟩⟩

structure GeneralPosition : Prop where
  arrange {A : OpenManifold 2} {Z : OpenManifold 1}
      [T2Space A.X] [SecondCountableTopology A.X]
      [T2Space Z.X] [SecondCountableTopology Z.X]
      {w : Set (A.X × Z.X)} {t : Ribbon (A.prod Z)}
      (op : IsOpen w) (sub : t.s ⊆ w) :
    ∃ t', MotionIn w t t' ∧ GenericProjection A Z t'.s

theorem GeneralPosition.diagramInduction (prep : GeneralPosition) : DiagramInduction where
  project := by
    intro A _ _ p u v P rules base op interval z hz level t sub
    let : T2Space R.X := inferInstanceAs (T2Space ℝ)
    let : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
    obtain ⟨t', k, h⟩ := prep.arrange (Z := R) (base.prod op) sub
    refine rules.motionIn k (h.of_generic_projection k.stop base (measured_real op interval) rules
        ?_)
    intro s ink m inj
    have vt : (ink.framedDiagram normalizedCrossingVerticalVelocity).Vertical :=
      fun _ n => ink.framedDiagram_v normalizedCrossingVerticalVelocity n
    exact rules.motionIn (flat_motionIn vt m inj interval hz)
      (level (ink.base inj) (image_subset_iff.mpr fun _ n => (m n).1))

  of_graphs := by
    intro A _ _ p u P rules base graph t sub
    let : Nonempty smoothCircle.X := inferInstanceAs (Nonempty Circle)
    let : T2Space smoothCircle.X := inferInstanceAs (T2Space Circle)
    let : SecondCountableTopology smoothCircle.X := inferInstanceAs (SecondCountableTopology Circle)
    obtain ⟨t', k, h⟩ := prep.arrange (Z := smoothCircle) (base.prod isOpen_univ) sub
    refine rules.motionIn k (h.of_generic_projection k.stop base measured_circle rules ?_)
    intro s ink m inj
    obtain ⟨f, hf, e⟩ := ink.graph inj
    have l := ink.base inj
    obtain ⟨g, eq, hg⟩ := extend_compact l.compact hf
    refine graph _ _ l (image_subset_iff.mpr fun _ n => (m n).1) g hg ?_
    exact e.trans (EqOn.image_eq fun _ n => Prod.ext rfl (eq n).symm)

end Diagram

end

end OAI.Geometry.ExoticSphere
