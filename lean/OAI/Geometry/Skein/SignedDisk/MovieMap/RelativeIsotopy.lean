import OAI.Geometry.Skein.SignedDisk.MovieEvaluation

/-!
Subdivision reduces invariance under an unframed isotopy relative to the boundary to comparisons on
small boxes.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box} {W Z : FramedSurface} {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}

lemma det_plane (L : TransversePlane →ₗ[ℝ] TransversePlane) :
    L.det = det (L (1, 0)) (L (0, 1)) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, det, mul_comm]

lemma cut_apply (L : TransversePlane →ₗ[ℝ] TransversePlane) (p q : TransversePlane) :
    det (L p) (L q) = L.det * det p q := by
  have expand (p : TransversePlane) : L p = p.1 • L (1, 0) + p.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  rw [det_plane, expand p, expand q]
  simp [det]; ring

lemma opt_mul {m : ℝ} (h : 0 < m) (x) : signOption (m*x) = signOption x := by
  simp [signOption, h.ne', mul_pos_iff_of_pos_left h]

/-- Inclusion of leaves preserving the oriented tangent on a vertical line. -/
structure Meets (X Y : FramedCurve) (u : ℝ) : Prop where
  sub : X.fiber u ⊆ Y.fiber u
  scale : ∀ p ∈ X.fiber u, ∃ m : ℝ, 0 < m ∧
    tangent (Y.conormal (u, p)) = m • tangent (X.conormal (u, p)) ∧
    vx (Y.conormal (u, p)) = m * vx (X.conormal (u, p)) ∧
    vy (Y.conormal (u, p)) = m * vy (X.conormal (u, p))

def SmoothY (X : FramedCurve) (u : ℝ) : Prop :=
  ∀ p ∈ X.fiber u, ∃ f : Space → ℝ, DifferentiableAt ℝ f (u, p) ∧
    ∀ᶠ w in 𝓝 (u, p), w ∈ X.support → f w = vy (X.conormal w)

abbrev RegularSlice (W : FramedSurface) := RegularAt (fun _ : ℝ => W) 0

lemma smoothY (i : MovieMap.RegularSlice W t u) : SmoothY (W.slice t) u := by
  intro p hp
  obtain ⟨g, c, -, e⟩ := i.implicitSurface p hp
  let j (w : Space) := ((0 : ℝ), t, w)
  have hj : ContDiff ℝ ∞ j := by unfold j; fun_prop
  have d : ContDiffAt ℝ ∞ (fun w => fiberDeriv g (j w)) (u, p) :=
    (continuous_fiberDeriv (n:=∞) c.self_of_nhds).comp (f := j) (u, p) hj.contDiffAt
  refine ⟨fun w => det (fiberDeriv g (j w) (0, e₃)) (fiberDeriv g (j w) (0, e₁)), ?_, ?_⟩
  · have d' := d.differentiableAt (by simp)
    unfold det; fun_prop
  filter_upwards [hj.continuous.continuousAt.eventually e] with w hw hw'
  rw [hw hw']; rfl

namespace Meets
variable {X Y : FramedCurve} {p : TransversePlane}

lemma dir (h : Meets X Y u) (p) (hp : p ∈ X.fiber u) :
    X.curve.direction (u, p) = Y.curve.direction (u, p) := by
  obtain ⟨_, m, -, x, -⟩ := h.scale _ hp
  change signOption _ = signOption _
  rw [x, opt_mul m]

lemma slope (h : Meets X Y u) (hp : p ∈ X.fiber u) :
    X.slope (u, p) = Y.slope (u, p) := by
  obtain ⟨_, m, -, x, y⟩ := h.scale _ hp
  rw [FramedCurve.slope, FramedCurve.slope, x, y, mul_div_mul_left _ _ m.ne']

lemma turn_iff (h : Meets X Y u) (hp : p ∈ X.fiber u) :
    vx (Y.conormal (u, p)) = 0 ↔ vx (X.conormal (u, p)) = 0 := by
  obtain ⟨_, m, -, x, -⟩ := h.scale _ hp
  simp [x, m.ne']

lemma regular (h : Meets X Y u) (c : RegularFiber Y.curve u) : X.transverse u ∧ X.separated u :=
  let ⟨f, g⟩ := regularFiber_params c
  ⟨fun _ hp => mt (h.turn_iff hp).mpr (f _ (h.sub hp)), InjOn.mono h.sub g⟩

lemma sharp (h : ∀ᶠ v in 𝓝 u, Meets X Y v) (i : SmoothY X u)
    (j : SmoothY Y u) (hg : Y.GenericAt u) : X.GenericAt u := by
  have k := h.self_of_nhds
  refine ⟨?_, ?_⟩
  · intro p hp tx
    have hy := k.sub hp
    have ty := (k.turn_iff hp).mpr tx
    obtain ⟨ny, ⟨g, dg, eg, w⟩, r, c⟩ := hg.fold _ hy ty
    obtain ⟨m, _, a, _, y⟩ := k.scale _ hp
    have nx : vy (X.conormal (u, p)) ≠ 0 := fun e => ny (by rw [y, e, mul_zero])
    refine ⟨nx, ?_, fun _ hq ne => mt (k.turn_iff hq).mpr (r _ (k.sub hq) ne),
      InjOn.mono k.sub c⟩

    obtain ⟨b, db, eb⟩ := i _ hp
    obtain ⟨d, dd, ed⟩ := j _ hy
    have bn : b (u, p) ≠ 0 := (eb.self_of_nhds hp).symm ▸ nx
    have dn : d (u, p) ≠ 0 := (ed.self_of_nhds hy).symm ▸ ny
    have dr : DifferentiableAt ℝ (fun w => b w / d w) (u, p) := by
      simp_rw [div_eq_mul_inv]; fun_prop (disch := assumption)
    refine ⟨fun w => (b w / d w) * g w, dr.mul dg, ?_, ?_⟩
    · filter_upwards [continuousAt_fst.eventually h, eg, eb, ed,
        dd.continuousAt.eventually_ne dn] with ⟨v, q⟩ t e f l n hq
      obtain ⟨_, _, _, x, y'⟩ := t.scale _ hq
      rw [e (t.sub hq), x]
      rw [div_mul_eq_mul_div, div_eq_iff n, f hq, l (t.sub hq), y']; ring
    · rw [fderiv_fun_mul dr dg]
      simp only [add_apply, smul_apply,
        smul_eq_mul, eg.self_of_nhds hy, ty, zero_mul, add_zero]
      rw [a, map_smul, smul_eq_mul] at w
      exact mul_ne_zero (div_ne_zero bn dn) (right_ne_zero_of_mul w)
  · intro p q hp hq ne e
    obtain ⟨v, w⟩ := hg.crossing _ _ (k.sub hp) (k.sub hq) ne e
    rw [k.slope hp, k.slope hq]
    exact ⟨v, fun _ hs ep eq' _ ht => w _ (k.sub hs) ep eq' _ (k.sub ht)⟩

end Meets

abbrev times (s : Box) := Icc s.a s.b

abbrev width (s : Box) := Icc s.l s.r

def Inside (s' s : Box) : Prop := times s' ⊆ times s ∧ width s' ⊆ width s

def boundaryBox (s : Box) := cube s.a s.b s.l s.r

lemma area_box (W : FramedSurface) (s : Box) :
    area W s = W.support ∩ boundaryBox s :=
  Set.ext fun _ => ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩

lemma Inside.area {s' : Box} (i : Inside s' s) (W : FramedSurface) :
    area W s' = area W s ∩ boundaryBox s' := by
  have k : boundaryBox s' ⊆ boundaryBox s := fun _ h => ⟨i.1 h.1, i.2 h.2⟩
  rw [area_box, area_box, inter_assoc, inter_eq_self_of_subset_right k]

structure Included (W Z : FramedSurface) (s : Box) : Prop where
  sub : area W s ⊆ area Z s
  like : ∀ p ∈ area W s, ∃ L : TransversePlane →ₗ[ℝ] TransversePlane,
    0 < L.det ∧ ∀ v, Z.conormal p v = L (W.conormal p v)

def RegularBox (W : FramedSurface) (s : Box) : Prop :=
  ∀ t ∈ times s, ∀ u ∈ width s, MovieMap.RegularSlice W t u

lemma regularBox (p : ValidDiagram W s) : MovieMap.RegularBox W s := p.regularFamily.regularAt

lemma RegularBox.part (h : MovieMap.RegularBox W s) {s'} (i : Inside s' s) :
    MovieMap.RegularBox W s' := fun _ t _ x => h _ (i.1 t) _ (i.2 x)

namespace Included

lemma part (h : Included W Z s) {s'} (i : Inside s' s) : Included W Z s' := by
  constructor
  · rw [i.area, i.area]
    exact inter_subset_inter_left _ h.sub
  · rw [i.area]; exact fun _ e => h.like _ e.1

lemma meets (h : Included W Z s) (time : t ∈ times s) (loc : u ∈ width s) :
    Meets (W.slice t) (Z.slice t) u := by
  refine ⟨fun _ e => (h.sub ⟨⟨time, e⟩, loc⟩).1.2, fun p hp => ?_⟩
  obtain ⟨L, c, g⟩ := h.like (t, u, p) ⟨⟨time, hp⟩, loc⟩
  have d (v) : (Z.slice t).conormal (u, p) v = L ((W.slice t).conormal (u, p) v) := g (0, v)
  simp only [tangent, vx, vy, vz, d, cut_apply]
  exact ⟨_, c, rfl, rfl, rfl⟩

lemma picture (h : Included W Z s) (w : MovieMap.RegularBox W s) (z : ValidDiagram Z s) :
    ValidDiagram W s := by
  have clear {t u} (time : t ∈ times s) (loc : u ∈ width s)
      (c : RegularFiber (Z.slice t).curve u) : RegularFiber (W.slice t).curve u :=
    let ⟨f, g⟩ := (h.meets time loc).regular c
    let ⟨_, _, e⟩ :=
      ((w _ time _ loc).localGraphs (FramedCurve.generic_of_regular _ _ f g)).regular_branches f g
    e.regularFiber
  have m := z.regularFamily
  have west : W.regularSide s.a s.b s.l :=
    fun _ t => clear t (left_mem_Icc.mpr m.width_pos.le) (m.left _ t)

  have east : W.regularSide s.a s.b s.r :=
    fun _ t => clear t (right_mem_Icc.mpr m.width_pos.le) (m.right _ t)
  have good {t} (time : t ∈ times s) (k : Z.genericOn t s.l s.r) :
      W.genericOn t s.l s.r := by
    intro u loc
    rcases loc.1.eq_or_lt with rfl | l
    · obtain ⟨f, g⟩ := regularFiber_params (west _ time)
      exact FramedCurve.generic_of_regular _ _ f g
    rcases loc.2.eq_or_lt with rfl | r
    · obtain ⟨f, g⟩ := regularFiber_params (east _ time)
      exact FramedCurve.generic_of_regular _ _ f g
    exact Meets.sharp (mem_of_superset (Icc_mem_nhds l r) (fun _ b => h.meets time b))
      (smoothY (w _ time _ loc)) (smoothY (m.regularAt _ time _ loc)) (k _ loc)
  exact ⟨m.time_lt, m.width_pos, w, west, east,
    good (left_mem_Icc.mpr m.time_lt.le) m.bottom, good (right_mem_Icc.mpr m.time_lt.le) m.top⟩

lemma read (h : Included W Z s) (e : area W s = area Z s)
    (time : t ∈ times s) (p : HorizontalReading Z t s.l s.r x) :
      HorizontalReading W t s.l s.r x := by
  refine (OrientedCurve.scan_congr p fun u loc => ?_).read
  have k := h.meets time loc
  have v : Z.fiber t u ⊆ W.fiber t u :=
    fun z b => (show (t, u, z) ∈ area W s by rw [e]; exact ⟨⟨time, b⟩, loc⟩).1.2
  exact ⟨v.antisymm k.sub, fun _ hp => (k.dir _ (v hp)).symm⟩

end Included

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box} {W Z : FramedSurface} {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}

open OAI.Topology.AlexanderSpanier (EulerBound)

lemma count (p : ValidDiagram W s) : EulerBound (area W s) 3 (χ (area W s)) := by
  obtain ⟨_, _, _, h⟩ := RepresentsOnBox.exists_representation p
  have v := h.ordinary.realizesMap.eulerCount
  rw [v.euler_eq]
  exact v

lemma compact (p : ValidDiagram W s) : IsCompact (area W s) := (count p).compact

def BoundaryDetermined (W : FramedSurface) (s : Box) : Prop :=
  ∀ f g : SpaceTime → Bool, ContinuousOn f (area W s) → ContinuousOn g (area W s) →
    EqOn f g (area W s \ core s.a s.b s.l s.r) → EqOn f g (area W s)

lemma BoundaryDetermined.lit (f : Film s x y) (h : f.lit) : BoundaryDetermined f.w s := by
  intro u v hu hv e p hp
  obtain ⟨q, hq, qb⟩ := h p hp
  have same {u : SpaceTime → Bool} (hu : ContinuousOn u (area f.w s)) : u p = u q :=
    (isPreconnected_connectedComponentIn.image _
      (hu.mono (connectedComponentIn_subset _ p))).subsingleton
        ⟨_, mem_connectedComponentIn hp, rfl⟩ ⟨_, hq, rfl⟩
  rw [same hu, same hv, e qb]

lemma BoundaryDetermined.part (h : BoundaryDetermined W s)
    {T : Set SpaceTime} (hc : IsClosed (area Z s)) (ht : IsClosed T)
    (d : Disjoint (area Z s) T) (e : area W s = area Z s ∪ T) : BoundaryDetermined Z s := by
  intro u v hu hv g
  let ext (u : SpaceTime → Bool) p := if p ∈ area Z s then u p else false

  have ce {u : SpaceTime → Bool} (hu : ContinuousOn u (area Z s)) :
      ContinuousOn (ext u) (area W s) := by
    rw [e]
    exact ContinuousOn.union_of_isClosed (hu.congr fun _ hp => ite_eq_left hp)
      (continuousOn_const.congr fun _ hp => ite_eq_right (Set.disjoint_left.mp d.symm hp)) hc ht
  have w := h _ _ (ce hu) (ce hv) (fun p hp => by
    unfold ext
    split
    · exact g ⟨‹_›, hp.2⟩
    · rfl)
  intro p hp
  simpa only [ext, ite_eq_left hp] using w (show p ∈ area W s from e.symm ▸ Or.inl hp)

variable {D}

lemma RepresentsLocalMap.pivot_one {j : CubeHom D x y} (p : RepresentsLocalMap D W s j)
    (h : BoundaryDetermined W s) :
    D.read.positiveEntry x y j = 1 := by
  have n : UniqueExtension W s.a s.b s.l s.r x y :=
    fun _ _ _ _ i k => h _ _ i.cont k.cont
      ((p.shape.states_eq_iff_agree_boundary (i.cont.mono sdiff_subset) (k.cont.mono sdiff_subset)
        i.bottom i.top k.bottom k.top).mp ⟨rfl, rfl⟩)
  obtain ⟨_, g, w⟩ := p
  rw [← g.class_eq, D.read.positiveEntry_cl]
  have eq :
      Equivariant.toOrdinary (D.read.matrix x y g.val) (Equivariant.positiveState y)
        (Equivariant.positiveState x) = 1 :=
    w.ordinary.realizesMap.base_coeff n
  rwa [Equivariant.toOrdinary_apply, Equivariant.stateScale_positive,
      Equivariant.stateScale_positive, div_one, one_mul] at eq

structure UniformlyBoundedCell (W : FramedSurface) (s : Box) : Prop where
  component_counts : RectangleEulerCount (area W s) (W.border s.a s.b s.l s.r)
  thin : AdmitsProjection W s.a s.b s.l s.r
  bettiZero_eq : b0 (area W s) = b0 (W.border s.a s.b s.l s.r)

lemma UniformlyBoundedCell.boundaryDetermined (c : UniformlyBoundedCell W s) :
    BoundaryDetermined W s :=
  c.component_counts.2.2.2

lemma RepresentsLocalMap.cell {j k : CubeHom D x y} (p : RepresentsLocalMap D W s j)
    (c : UniformlyBoundedCell W s)
    (g : Morita.Homogeneous ⟨0, MovieMap.degree W s A B⟩ k) (h : D.read.positiveEntry x y k = 1) :
      j = k :=
  positiveEntry_injOn D.read p.shape c.component_counts c.thin c.bettiZero_eq p.homogeneous g
    ((p.pivot_one c.boundaryDetermined).trans h.symm)

lemma row_length_add {A A' L} (m : boundaryList A ++ boundaryList A' = boundaryList L) :
    A.n + A'.n = L.n := by simpa [boundaryList] using congrArg List.length m

lemma degree_add {A' B' L R : OrientedBoundary} {U : FramedSurface}
    (m : Merge A B A' B' L R) (x : Word A B) (x' : Word A' B') (z : Word L R)
    (p : ValidDiagram W s) (p' : ValidDiagram Z s)
    (d : Disjoint (area W s) (area Z s)) (e : area U s = area W s ∪ area Z s) :
    MovieMap.degree U s L R = MovieMap.degree W s A B + MovieMap.degree Z s A' B' := by
  have i : EulerBound (area W s ∩ area Z s) 2 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.mp d]
    exact EulerBound.empty
  unfold MovieMap.degree
  rw [e, ((count p).union (count p') i).euler_eq]
  have := two_mul_boundaryCard x; have := two_mul_boundaryCard x'; have := two_mul_boundaryCard z
  have := row_length_add m.left; have := row_length_add m.right
  omega

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box} {W Z : FramedSurface} {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}

variable {D} {j : CubeHom D x y}
open Lee.Movie

def RelativeIsotopy (s : Box) := TangleMovie.GenericProjection.SupportedIsotopy (Subdivision.window s.a s.b s.l s.r)

variable {f : ℝ → SpaceTime → SpaceTime}

lemma RelativeIsotopy.area (i : RelativeIsotopy s f) (W : FramedSurface) :
    area (W.pullback (f 1)) s = f 1 ⁻¹' area W s := by
  let d := (Subdivision.window s.a s.b s.l s.r).region
  have h : d ⊆ boundaryBox s := fun _ p =>
    ⟨Ioo_subset_Icc_self p.1, Ioo_subset_Icc_self p.2⟩
  rw [area_box, area_box]
  refine Set.ext fun p => and_congr Iff.rfl ?_
  by_cases hp : p ∈ d
  · exact iff_of_true (h hp) (h ((GenericProjection.SupportedIsotopy.mem_region_iff i _ _).mpr hp))
  rw [(GenericProjection.SupportedIsotopy.fixes_outside i _ _ hp).1]

lemma Included.etched (h : Included W Z s) (i : RelativeIsotopy s f) :
    Included (W.pullback (f 1)) (Z.pullback (f 1)) s where
  sub := by rw [i.area,i.area]; exact preimage_mono h.sub
  like := by
    rw [i.area]
    intro p hp
    obtain ⟨L, a, g⟩ := h.like (f 1 p) hp
    exact ⟨L, a, fun v => g _⟩

lemma ambient_isotopy_moves (p : ValidDiagram W s) (i : RelativeIsotopy s f) :
    BoxDeformation W (W.pullback (f 1)) s.a s.b s.l s.r :=
  p.deforms (Subdivision.side_isotopy subset_rfl i)

lemma RepresentsLocalMap.etched (p : RepresentsLocalMap D W s j) (i : RelativeIsotopy s f) :
    RepresentsLocalMap D (W.pullback (f 1)) s j := p.moves (ambient_isotopy_moves p.picture i)

lemma carved_ok (p : Subdivided W a b l r) : RegularEnds.RegularBox W a b l r := by
  cases p <;> assumption

lemma carved_ind {K : Box → Prop} (p : Subdivided W s.a s.b s.l s.r)
    (cell : ∀ {s}, ValidDiagram W s → UniformlyBoundedCell W s → K s)
    (panel : ∀ {a t b l r : ℝ},
      ValidDiagram W ⟨a, t, l, r⟩ → ValidDiagram W ⟨t, b, l, r⟩ →
      Inside ⟨a, t, l, r⟩ ⟨a, b, l, r⟩ → Inside ⟨t, b, l, r⟩ ⟨a, b, l, r⟩ →
      K ⟨a, t, l, r⟩ → K ⟨t, b, l, r⟩ → K ⟨a, b, l, r⟩)
    (stack : ∀ {a b l u r : ℝ},
      ValidDiagram W ⟨a, b, l, u⟩ → ValidDiagram W ⟨a, b, u, r⟩ →
      Inside ⟨a, b, l, u⟩ ⟨a, b, l, r⟩ → Inside ⟨a, b, u, r⟩ ⟨a, b, l, r⟩ →
      K ⟨a,b,l,u⟩ → K ⟨a,b,u,r⟩ → K ⟨a,b,l,r⟩) : K s := by
  obtain ⟨a, b, l, r⟩ := s
  change Subdivided W a b l r at p
  induction p with
  | cell h v w d => exact cell h ⟨v,w,d⟩
  | splitVertical _ h k ih ik =>
    exact panel (carved_ok h) (carved_ok k)
      ⟨Icc_subset_Icc le_rfl (carved_ok k).regularFamily.time_lt.le, subset_rfl⟩
      ⟨Icc_subset_Icc (carved_ok h).regularFamily.time_lt.le le_rfl, subset_rfl⟩ ih ik

  | stack _ h k ih ik =>
    exact stack (carved_ok h) (carved_ok k)
      ⟨subset_rfl, Icc_subset_Icc le_rfl (carved_ok k).regularFamily.width_pos.le⟩
      ⟨subset_rfl, Icc_subset_Icc (carved_ok h).regularFamily.width_pos.le le_rfl⟩ ih ik

private lemma from_carved (c : Subdivided Z s.a s.b s.l s.r) (p : RepresentsLocalMap D Z s j)
    (w : MovieMap.RegularBox W s) (h : Included W Z s) (e : area W s = area Z s) :
    RepresentsLocalMap D W s j := by
  let K (s : Box) := ∀ {A B} {x y : Word A B} {j : CubeHom D x y}, RepresentsLocalMap D Z s j →
    MovieMap.RegularBox W s → Included W Z s → area W s = area Z s → RepresentsLocalMap D W s j
  refine carved_ind (K := K) c ?_ ?_ ?_ p w h e
  · intro s z v _ _ _ _ j p w h e
    obtain ⟨k, q⟩ := RepresentsLocalMap.between D (h.picture w z)
      (h.read e (left_mem_Icc.mpr z.regularFamily.time_lt.le) p.shape.south)
      (h.read e (right_mem_Icc.mpr z.regularFamily.time_lt.le) p.shape.north)
    have b : BoundaryDetermined W s := by unfold BoundaryDetermined; rw [e]; exact v.boundaryDetermined
    have l := q.homogeneous; unfold MovieMap.degree at l; rw [e] at l
    exact (p.cell v l (q.pivot_one b)).symm ▸ q
  · intro _ _ _ _ _ v z i r iv iz _ _ _ _ _ p w h e
    obtain ⟨_, _, _, f, g, rfl⟩ := p.slices v z
    exact (iv f (w.part i) (h.part i) (by rw [i.area, i.area, e])).vert
      (iz g (w.part r) (h.part r) (by rw [r.area, r.area, e]))
  · intro _ _ _ _ _ v z i r iv iz _ _ _ _ _ p w h e
    obtain ⟨f, g⟩ := p.sections v z
    exact (iv f (w.part i) (h.part i) (by rw [i.area, i.area, e])).row
      (iz g (w.part r) (h.part r) (by rw [r.area, r.area, e]))

theorem RepresentsLocalMap.unframed (p : RepresentsLocalMap D Z s j) (w : MovieMap.RegularBox W s)
    (h : Included W Z s) (e : area W s = area Z s) : RepresentsLocalMap D W s j := by
  obtain ⟨f, i, _, c⟩ := Subdivision.subdivide p.picture zero_lt_one
  change RelativeIsotopy s f at i
  have m := ambient_isotopy_moves (h.picture w p.picture) i
  exact (from_carved c (p.etched i) (regularBox m.symm.first) (h.etched i)
    (by rw [i.area,i.area,e])).moves m.symm

variable (D)

def movieRule : FilmEvaluation D where
  exists_film := exists_moviePresentation
  eval := movieClass D
  graded f := (movieClass_ok D f).homogeneous
  represents f := (movieClass_ok D f).realizes
  normalized f h := (movieClass_ok D f).pivot_one (BoundaryDetermined.lit f h)
  unframed f g e h := (movieClass_ok D f).unique
    ((movieClass_ok D g).unframed (regularBox f.picture) ⟨e.subset, h⟩ e)

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
