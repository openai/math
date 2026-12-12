import OAI.Geometry.DifferentialTopology.Surgery.RectangleTransport
import OAI.Geometry.DifferentialTopology.Surgery.SphereExtensions

/-!
Use transverse punctures and small rectangle circuits to measure transport around a smooth
codimension-two sheet.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U V : Set X} {x : X}

structure NormalCoordinate (U : Set X) (μ : X→RealPlane) (x : X) : Prop where
 smoothAt : SmoothAt μ x
 surjectiveDeriv : SurjectiveDeriv μ x
 zero : μ x = 0
 outside_iff : ∀ᶠ y in 𝓝 x, y ∉ U ↔ μ y = 0

lemma realPlane_d (x : RealPlane) : localDim x = 2 := by
  rw[localDim_split, localDim_low, localDim_low, finrank_self]

def RegularSheetHit (U : Set X) (p : TestMap X) (x : X) : Prop :=
 ∃ a : p.Dom, p.map a = x ∧ 2+localDim a = localDim x ∧ SmoothAt p.map a ∧ ∀ᶠv in 𝓝 a, p.map v ∉ U

variable {μ : X→RealPlane}

lemma NormalCoordinate.exists_testMap (h : NormalCoordinate U μ x) :
    ∃p : TestMap X, ∀ᶠy in 𝓝 x, y ∉ U→RegularSheetHit U p y := by
 obtain ⟨l, a⟩ := h.surjectiveDeriv.exists_kernel_chart h.smoothAt
 obtain ⟨m, i⟩ := a.smoothInverseAt
 let p := testMap (fun z => m (0, z))
 refine ⟨p, ?_⟩
 filter_upwards[h.outside_iff, i.eventually, eventually_eventually_nhds.mpr h.outside_iff] with y b
   k r u
 have d := k.flip
 rw[b.mp u] at d
 have e:m (0,l y)=y:=by simpa[b.mp u] using k.toSmoothLeftInverseAt.left_apply
 refine ⟨l y, e, ?_, ?_, ?_⟩
 · have v := k.regularAt.dim_eq
   rw[localDim_split] at v
   rw [←realPlane_d (μ y), v];rfl
 · exact (show SmoothAt (fun z => ((0 : RealPlane), z)) (l y) by fun_prop).compWith d.smoothAt
 let j := show Tendsto (fun z => ((0 : RealPlane), z)) (𝓝 (l y)) (𝓝 (0, l y)) from
    continuousAt_const.prodMk_nhds continuousAt_id.tendsto
 filter_upwards[(d.smoothAt.cont.tendsto.comp j).eventually (e.symm ▸ r),
     j.eventually d.left] with v c z
 exact c.mpr (congr_arg Prod.fst z)

structure ThinComplement (U V G : Set X) : Prop where
 isOpen_inner : IsOpen U
 isOpen_outer : IsOpen V
 subset : U ⊆ V
 normal : ∀x ∈ V\U, x ∈ G→∃ μ, NormalCoordinate U μ x
 residual_dim : ∃ n, SmoothDimLE n ((V \ U) \ G) ∧ ∀x ∈ (V \ U) \ G, 2+n < localDim x

variable {R : Set X}

lemma ThinComplement.covered_by_charts (a : ThinComplement U V R) :
   ∃A : Set (TestMap X), A.Countable ∧ ∀x ∈ V\U, x ∈ R→∃p ∈ A, RegularSheetHit U p x := by
   classical
   let W := (V\U)∩R
   choose p h using (show ∀x, ∃p : TestMap X, x ∈ W→∀ᶠy in 𝓝 x, y ∉ U→RegularSheetHit U p y from by
      intro x; by_cases i : x ∈ W
      · obtain ⟨_, l⟩ := a.normal x i.1 i.2
        obtain ⟨p, d⟩ := l.exists_testMap
        exact ⟨p, fun _ => d⟩
      exact ⟨testMap (id:X→X),by simp[i]⟩)
   obtain ⟨T,_,b,d⟩:=countable_cover_nhdsWithin (f:=fun x=>{y|y∉U→RegularSheetHit U (p x) y})
      (fun x (m : x ∈ W) => mem_nhdsWithin_of_mem_nhds (h x m))
   refine ⟨_, b.image p, ?_⟩
   intro x v r
   obtain ⟨u, z, w⟩ := mem_iUnion₂.mp (d ⟨v, r⟩)
   exact ⟨_, mem_image_of_mem p z, w v.2⟩

structure TransversePuncture (U : Set X) (f : RealPlane→X) (z : RealPlane) : Prop where
 smoothAt : SmoothAt f z
 exists_normal : ∃μ, NormalCoordinate U μ (f z)
 regular_normal : ∀μ, NormalCoordinate U μ (f z)→RegularAt (μ∘f) z

variable {f : RealPlane→X} {z : RealPlane}

lemma RegularSheetHit.transverse_hit {p : TestMap X} (u : ∃μ, NormalCoordinate U μ (f z))
    (b : RegularSheetHit U p (f z))
    (m : ∀t : p.Dom, SmoothAt p.map t → localDim z+localDim t ≤ localDim (f z)→f z =
        p.map t→ TransverseAt f p.map z t) :
    TransversePuncture U f z := by
    obtain ⟨t, r, h, a, c⟩ := b
    have B := m t a ((realPlane_d z).symm ▸ h.le) r.symm
    refine ⟨B.smooth_left, u, ?_⟩
    intro μ j
    have d : μ∘p.map=ᶠ[𝓝 t]fun _ => μ (p.map t) := by
       filter_upwards[a.cont.eventually (r.symm ▸ j.outside_iff), c] with v s w
       exact (s.mp w).trans (r.symm ▸ j.zero.symm)
    have i := B.surjective_normal j.smoothAt j.surjectiveDeriv d
    exact ⟨⟨B.smooth_left.compWith j.smoothAt, (injectiveDeriv_iff_surjectiveDeriv
            (B.smooth_left.compWith j.smoothAt) (by rw [realPlane_d, realPlane_d])).2 i⟩, i⟩

lemma TransversePuncture.isolated (a : TransversePuncture U f z) : ∀ᶠy in 𝓝 z, f y ∉ U→y = z := by
 obtain ⟨μ, u⟩ := a.exists_normal
 obtain ⟨T, l, j⟩ := (a.regular_normal _ u).toImmersionAt.inj
 filter_upwards[l, a.smoothAt.cont.eventually u.outside_iff] with y r s w
 exact j r (mem_of_mem_nhds l) ((s.mp w).trans u.zero.symm)

variable {K : Set RealPlane}

lemma ThinComplement.pierce (a : ThinComplement U V R) (k : IsCompact K) (b : MapsTo f K V)
    (c : ContinuousOn f K) :
   ∃ᶠg in compactOpenNhds K f, (∀ z ∈ K, SmoothAt g z) ∧ MapsTo g K V ∧
     ∀ z ∈ K, g z ∉ U →g z ∈ R ∧ TransversePuncture U g z := by
   obtain ⟨A, l, m⟩ := a.covered_by_charts
   obtain ⟨n, ⟨B, r, s⟩, u⟩ := a.residual_dim
   refine ((frequently_generalPosition k (l.union r) c).and_eventually
     (compactOpenNhds_open k Subset.rfl a.isOpen_outer b)).mono ?_
   rintro g ⟨t, i⟩
   refine ⟨t.smoothAt, i, ?_⟩
   intro z y p
   have v : g z ∈ V\U := ⟨i y, p⟩
   have h : g z ∈ R := by
    by_contra e
    have d := u _ ⟨v, e⟩
    obtain ⟨q, w, x, j, g, e₁⟩ := s _ ⟨v, e⟩
    have lt := lt_of_le_of_lt (add_le_add (realPlane_d z).le g) d
    exact lt.not_ge (t.transverse_test z y (by simp) q (.inr w) x j lt.le e₁.symm).localDim_le
   obtain ⟨q, d, j⟩ := m _ v h
   exact ⟨h, j.transverse_hit (a.normal _ v h) (t.transverse_test z y (by simp) q (.inl d))⟩

lemma finite_punctures (k : IsCompact K) (o : IsOpen U) (c : ContinuousOn f K)
  (z:∀ y∈K,f y∉U→TransversePuncture U f y):{y| y∈K ∧ f y∉U}.Finite:=
 (OAI.Topology.Compactness.finite_of_locally_isolated k) fun y l => by
   by_cases m : f y ∈ U
   · exact ((c y l).eventually (o.mem_nhds m)).mono fun _ w i => (i w).elim
   exact (z y l m).isolated.filter_mono nhdsWithin_le_nhds

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

def rectBoundary (x y : OrientedInterval) := rect x y\rectInterior x y

lemma boundaryPaths_rectBoundary (x y : OrientedInterval) :
    BoundaryPaths (rectBoundary x y) x y := by
 exact ⟨⟨by unfold horizontalPath;fun_prop,
           fun _ => ⟨⟨x.interval_param _, y.left_mem⟩, fun p => lt_irrefl _ p.2.1⟩⟩,
        ⟨by unfold verticalPath;fun_prop,
           fun _ => ⟨⟨x.right_mem, y.interval_param _⟩, fun p => lt_irrefl _ p.1.2⟩⟩,
        ⟨by unfold horizontalPath;fun_prop,
           fun _ => ⟨⟨x.interval_param _, y.right_mem⟩, fun p => lt_irrefl _ p.2.2⟩⟩,
        ⟨by unfold verticalPath;fun_prop,
           fun _ => ⟨⟨x.left_mem, y.interval_param _⟩, fun p => lt_irrefl _ p.1.1⟩⟩⟩

lemma contour_rectBoundary (x y : OrientedInterval) :
    ContinuousInto (contour x y) (rectBoundary x y) := by
 exact (boundaryPaths_rectBoundary x y).supported_boundary

lemma rect_compact (x y : OrientedInterval) : IsCompact (rect x y) :=
  isCompact_Icc.prod isCompact_Icc

lemma rectBoundary_compact (x y : OrientedInterval) : IsCompact (rectBoundary x y) :=
 (rect_compact _ _).diff (isOpen_Ioo.prod isOpen_Ioo)

variable {f : RealPlane→X} {x y : OrientedInterval} {b : X}

omit [SmoothRetract X] in

lemma boundary_transport_in_product
 {K : Finset RealPlane}{D : Finset RealPlane→Set G}
 (h : PathCharacter U H) (c : ContinuousOn f (rect x y)) (p : InteriorPunctures (f ⁻¹' U) K x y)
 (t : UnionProduct K D)
 (a : ∀z ∈ K, ∀ᶠr in 𝓝[>]0, ∀g ∈ transportValues U H b (f (squareLoop z r 0)),
     (g ◩ H (f∘squareLoop z r)) ∈ D {z}) :
 ∀g ∈ transportValues U H b (f (lowerLeft x y)), (g ◩ H (f∘contour x y)) ∈ D K := by
  intro g i
  let S := rect x y \ ↑K
  have q : InteriorPunctures S K x y := ⟨p.inside, Subset.rfl⟩
  have c' : ContinuousOn f S := c.mono sdiff_subset
  have v : MapsTo f S U := p.punctured_subset
  let h' := h.pullback c' v
  rw[show H (f∘contour x y) = circuit (fun p => H (f∘p)) x y from contour_val h'
      q.supported_boundary]
  let B:Finset RealPlane→Set G := fun I=>{r|g ◩ r∈D I}
  have d:UnionProduct K B:=⟨show (g ◩ 1)∈D ∅ from by simpa using t.one_mem,
     fun {l m e f} u v d r s=>show (g ◩ (e*f))∈D (l∪m) by rw [map_mul];exact t.mul_mem u v d r s⟩
  have w := small_rectangle_circuit_mem (b := lowerLeft x y) h' d (fun z m =>
          (a z m).mono fun r j n k => show (g ◩ n ◩ H (f∘squareLoop z r)) ∈ D {z} from
           conj_mul g n _ ▸ j _ (h.chain i (transportValues_pullback_subset c' v k))) q 1 (h'.one_mem q.supported_boundary.base)
  rw[conj_one] at w;exact w

variable {D : Set G}

structure Multiplicative (D : Set G) : Prop where
 one_mem : 1 ∈ D
 mul_mem : ∀{g h}, g ∈ D→h ∈ D→g*h ∈ D

def LocalCircuitValues (R U : Set X) (D : Set G) (H : (Time→X)→G) (b : X) : Prop :=
 ∀{f : RealPlane→X}{z}, f z ∈ R→TransversePuncture U f z→
      ∀ᶠr in 𝓝[>]0, ∀g ∈ transportValues U H b (f (squareLoop z r 0)), (g ◩ H (f∘squareLoop z r)) ∈
        D

variable {R V : Set X}

lemma smooth_boundary_transport_mem
 (h : PathCharacter U H) (c : ContinuousOn f (rect x y))
 (k : MapsTo f (rectBoundary x y) U) (o : IsOpen U)
 (v : ∀z ∈ rect x y, f z ∉ U→f z ∈ R ∧ TransversePuncture U f z)
 (d : Multiplicative D)(l : LocalCircuitValues R U D H b) :
 ∀g ∈ transportValues U H b (f (lowerLeft x y)), (g ◩ H (f∘contour x y)) ∈ D := by
 let i := finite_punctures (rect_compact x y) o c (fun z a m => (v z a m).2)
 have e (z : RealPlane) : z ∈ i.toFinset ↔ z ∈ rect x y ∧ f z ∉ U := i.mem_toFinset
 have p : InteriorPunctures (f ⁻¹' U) i.toFinset x y :=
   ⟨fun z m => not_not.mp (fun j => ((e z).mp m).2 (k ⟨((e z).mp m).1, j⟩)),
    fun z s => not_not.mp (fun j => s.2 ((e z).mpr ⟨s.1, j⟩))⟩
 exact boundary_transport_in_product (D := fun _ => D) h c p ⟨d.one_mem, fun _ _ _ => d.mul_mem⟩
   (fun z a =>
    let q := v z ((e z).mp a).1 ((e z).mp a).2
    l q.1 q.2)

lemma boundary_transport_mem
 (h : PathCharacter U H)(a : ThinComplement U V R)
 (c : ContinuousOn f (rect x y)) (v : MapsTo f (rect x y) V)
 (k : MapsTo f (rectBoundary x y) U)
 (d : Multiplicative D)(l : LocalCircuitValues (R∩V) U D H b) :
 ∀g ∈ transportValues U H b (f (lowerLeft x y)), (g ◩ H (f∘contour x y)) ∈ D := by
   let F : rectBoundary x y ⊆ rect x y := sdiff_subset
   obtain ⟨r, ⟨s, t, j⟩, e⟩ := ((a.pierce (rect_compact x y) v c).and_eventually
        ((compactOpenNhds_rel (rectBoundary_compact x y) (c.mono F) a.isOpen_inner k).filter_mono
            (compactOpenNhds_mono F (fun _ _ => rfl)))).exists
   have i : ContinuousOn r (rect x y) := fun z w => (s z w).cont.continuousWithinAt
   have o := e (i.mono F) ∅ (by simp)
   obtain ⟨n, u, y⟩ := HomotopicOn.conjugate h o (contour_rectBoundary x y) (by simp)
   intro g m
   rw[y, ←conj_mul]
   rw [contour_zero] at u
   refine smooth_boundary_transport_mem h i o.swap.maps a.isOpen_inner (R := R∩V)
    (fun z q h => ⟨⟨(j _ q h).1, t q⟩, (j _ q h).2⟩) d l _ (h.chain m u)

def unitRange : OrientedInterval := ⟨0, 1, zero_lt_one⟩

def clampTime := (projIcc (0 : ℝ) 1 zero_le_one)

lemma clampTime_param (t : Time) : clampTime (unitRange.param t) = t := by
  simp[OrientedInterval.param, unitRange, clampTime]

variable {p : Time→X}

theorem null_loop_transport_mem
 (h : PathCharacter U H)(a : ThinComplement U V R)
 (d : Multiplicative D)(l : LocalCircuitValues (R∩V) U D H b)
 (s : ContinuousInto p U) (m : p 0 = b)(n : p 1 = b)
 (e : TrivialTransport V p) : H p ∈ D := by
  have z : b ∈ U := m ▸ s.mem 0
  have r := s.mono a.subset
  let W := fun _ : Time => b
  have c : SameTransport V p W := fun _ t => (e _ t).trans (t.const _ (a.subset z)).symm
  obtain ⟨g, t⟩ := c.pathSquare r (.const (a.subset z)) m n
  let f := fun w : RealPlane => g (clampTime w.2, clampTime w.1)
  have cf : Continuous f := t.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk
    (continuous_projIcc.comp continuous_fst))
  have p0:clampTime 0=0:=by simp[clampTime]
  have p1:clampTime 1=1:=by simp[clampTime]

  have a1:f∘horizontalPath unitRange 0=p:=by funext; simp[horizontalPath,f,p0,clampTime_param,t.left]
  have a2:f∘verticalPath unitRange 1=W:=by funext; simp[verticalPath,f,p1,t.finish,W,n]
  have a3:f∘horizontalPath unitRange 1=W:=by funext; simp[horizontalPath,f,p1,t.right,W]
  have a4:f∘verticalPath unitRange 0=W:=by funext; simp[verticalPath,f,p0,t.start,W,m]
  have a5:f (lowerLeft unitRange unitRange)=b:=by simp[f,lowerLeft,unitRange,p0,t.start,m]
  have j : MapsTo f (rectBoundary unitRange unitRange) U := by
     intro u w
     rcases eq_or_lt_of_le w.1.1.1 with i|i
     · unfold f;erw[←i, p0, t.start, m];exact z
     rcases eq_or_lt_of_le w.1.1.2 with h₁|h₁
     · unfold f;erw[h₁, p1, t.finish, n];exact z
     rcases eq_or_lt_of_le w.1.2.1 with h₂|h₂
     · unfold f;erw[←h₂, p0, t.left];exact s.mem _
     rcases eq_or_lt_of_le w.1.2.2 with h₃|h₃
     · unfold f;erw[h₃, p1, t.right];exact z
     exact (w.2 ⟨⟨i, h₁⟩, ⟨h₂, h₃⟩⟩).elim
  have i :=
    boundary_transport_mem h a cf.continuousOn (fun _ _ => t.mem _) j d l 1 (a5.symm ▸ h.one_mem z)
  have h0 := h.pullback cf.continuousOn j
  have q := contour_val h0 (boundaryPaths_rectBoundary unitRange unitRange)
  unfold circuit at q
  rw [conj_one, q] at i
  dsimp only at i
  erw [a1, a2, a3, a4, h.const _ z] at i
  simpa using i

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {U : Set RealPlane} {G : Type} [Group G] {H : (Time → RealPlane) → G}

lemma multiplicative_one : Multiplicative ({1} : Set G) :=
  ⟨rfl, fun p q => by simp[mem_singleton_iff.mp p, mem_singleton_iff.mp q]⟩

lemma KillsLoops.trivialTransport {X : Type}[TopologicalSpace X] {V W : Set X} {p : Time→X}
   (q : KillsLoops V W)(i : ContinuousInto p W)(e : p 1 = p 0) : TrivialTransport V p :=
   fun _ h => q _ h i e.symm

variable {E : Type}[NormedAddCommGroup E][NormedSpace ℝ E]

lemma convex_killsLoops {V : Set E} (a : Convex ℝ V) : KillsLoops V V := by
  intro G _ J h p i e
  have := i.continuous
  let f : Time×Time→E := fun z => (1-z.2.val) • p z.1+z.2.val • p 0
  have u:ContinuousInto f V:=⟨by unfold f;fun_prop,fun z=>a (i.mem _) (i.mem _)
     (sub_nonneg.mpr z.2.prop.2) z.2.prop.1 (by ring)⟩
  obtain ⟨l, -, d⟩ := h.conjugate_homotopic u (fun t => by simp [f, e])
  simpa[f, h.const _ (i.mem 0)] using d

lemma puncture_nhds {X : Type}[TopologicalSpace X] {x : X} {A : Set X}
   (u : A∈𝓝 x) : A\{x}∈𝓝[≠]x := eventually_punctured_iff.mpr
     ((show ∀ᶠy in 𝓝 x, y ∈ A from u).mono fun _ i j => ⟨i, j⟩)

lemma squareLoop_conjugate (h : PathCharacter U H) (k : U∈𝓝[≠](0 : RealPlane)) :
    ∀ᶠr in 𝓝[>]0, ∀ᶠs in 𝓝[>]0, ∃g ∈ transportValues U H (squareLoop 0 r 0) (squareLoop 0 s 0),
       H (squareLoop 0 r) = g ◩ H (squareLoop 0 s) := by
    obtain ⟨δ, m, j⟩ := nhds_basis_closedBall.mem_iff.mp (eventually_punctured_iff.mp k)
    filter_upwards[self_mem_nhdsWithin, (eventually_le_nhds m).filter_mono
        nhdsWithin_le_nhds] with r (d : 0 < r) a
    filter_upwards[self_mem_nhdsWithin, (eventually_le_nhds d).filter_mono
        nhdsWithin_le_nhds] with s (e : 0 < s) b
    have w :
        InteriorPunctures U {0} (radiusRange (0 : RealPlane).1 r d)
          (radiusRange (0 : RealPlane).2 r d) := by
       constructor
       · simp [rectInterior, interior_eq_ball, d]
       rw [rect_ball]
       intro x i
       exact j (closedBall_subset_closedBall a i.1) (by simpa using i.2)
    simp only [squareLoop]
    rw [contour_crop _ d, contour_zero, contour_val h w.supported_boundary]
    exact contour_transportValues h w s e (by rw [rect_ball];exact closedBall_subset_closedBall b)

def puncturedPlane (U : Set RealPlane) := U\{0}

lemma normalCoordinate_id (u : U∈𝓝 (0 : RealPlane)) : NormalCoordinate (puncturedPlane U) id 0 := by
   exact ⟨SmoothAt.id _, (SmoothInverseAt.id (0 : RealPlane)).regularAt.surjectiveDeriv, rfl, by
     filter_upwards [u] with x i
     simp[puncturedPlane, i]⟩

lemma puncturedDisk_thinComplement (o : IsOpen U) (w : (0 : RealPlane) ∈ U) :
    ThinComplement (puncturedPlane U) U {0} := by
   refine ⟨o.sdiff isClosed_singleton, o, sdiff_subset, fun x _ i => by
    obtain rfl := mem_singleton_iff.mp i
    exact ⟨_, normalCoordinate_id (o.mem_nhds w)⟩, 0, ?_, ?_⟩
   · exact SmoothDimLE.empty.subset (fun _ i => i.1.2 ⟨i.1.1, i.2⟩)
   intro x i
   exact (i.1.2 ⟨i.1.1, i.2⟩).elim

lemma Pin.trivialOnLoops (o : IsOpen U) (w : (0 : RealPlane) ∈ U) (v : Convex ℝ U)
 (h : PathCharacter (puncturedPlane U) H)
 (a : ∃ᶠr in 𝓝[>]0, H (squareLoop 0 r) = 1) : TrivialOnLoops H (puncturedPlane U) := by
  intro p i e
  have n := o.mem_nhds w
  let u := puncture_nhds n
  have y : ∀ᶠr in 𝓝[>]0, H (squareLoop 0 r) = 1 := (squareLoop_conjugate h u).mono fun r d =>
    let ⟨_, l, m, _, j⟩ := (a.and_eventually d).exists
    by rw [j,l,map_one]
  refine mem_singleton_iff.mp (null_loop_transport_mem h (puncturedDisk_thinComplement o w)
      multiplicative_one ?_ i rfl e.symm
      (KillsLoops.trivialTransport (convex_killsLoops v) (i.mono sdiff_subset) e.symm))
  intro f z j m
  have eq : f z = 0 := j.1
  have r : RegularAt f z := m.regular_normal id (eq.symm ▸ normalCoordinate_id n)
  filter_upwards [squareLoop_detSign h u r eq, y] with t T L
  intro g _
  obtain ⟨_, -, j⟩ := T
  rw[j, L, one_zpow, map_one, map_one]
  exact rfl

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

structure NormalDiskChart (f : RealPlane×RealPlane→X) (U : Set X) (A B : Set RealPlane) : Prop where
 isOpen_left : IsOpen A
 isOpen_right : IsOpen B
 convex_left : Convex ℝ A
 convex_right : Convex ℝ B
 zero_mem : (0 : RealPlane) ∈ B
 regular : InjectiveRegularOn f (A×ˢB)
 outside_iff : ∀z ∈ A×ˢB, f z ∉ U ↔ z.2 = 0

def IsNormalPatch (U W : Set X) : Prop := ∃A B f, NormalDiskChart f U A B ∧ f '' (A×ˢB) = W

def puncturedProduct (A B : Set RealPlane) := A×ˢpuncturedPlane B

def patchImage (f : RealPlane×RealPlane→X) (A B : Set RealPlane) := f '' (A×ˢB)

def patchExterior (f : RealPlane×RealPlane→X) (A B : Set RealPlane) (U : Set X) :=
  U∩patchImage f A B

variable {f : RealPlane×RealPlane→X} {A B : Set RealPlane} {W : Set X}

lemma IsNormalPatch.isOpen (m : IsNormalPatch U W) : IsOpen W := by
  obtain ⟨a, b, h, w, rfl⟩ := m
  refine isOpen_iff_mem_nhds.mpr (fun x n => ?_)
  obtain ⟨v, i, rfl⟩ := n
  exact (w.regular.regularAt v i).image_mem_nhds ((w.isOpen_left.prod w.isOpen_right).mem_nhds i)

lemma NormalDiskChart.isNormalPatch (m : NormalDiskChart f U A B) :
    IsNormalPatch U (patchImage f A B) :=
  ⟨_, _, _, m, rfl⟩

lemma puncturedProduct_sub : puncturedProduct A B ⊆ A×ˢB := prod_mono Subset.rfl sdiff_subset

lemma NormalDiskChart.image (m : NormalDiskChart f U A B) :
   MapsTo f (puncturedProduct A B) (patchExterior f A B U) :=
    fun _ i => ⟨not_not.mp (fun j => i.2.2 ((m.outside_iff _ (puncturedProduct_sub i)).mp j)),
               mem_image_of_mem _ (puncturedProduct_sub i)⟩

structure InverseDiskChart (f : RealPlane×RealPlane→X) (U : Set X) (A B : Set RealPlane)
    (q : X→RealPlane×RealPlane) :
    Prop extends NormalDiskChart f U A B where
 maps_back : ∀x ∈ patchImage f A B, q x ∈ A×ˢB
 inverse : ∀z ∈ A×ˢB, SmoothInverseAt f q z
 inverse_symm : ∀x ∈ patchImage f A B, SmoothInverseAt q f x

lemma NormalDiskChart.inverseDiskChart (m : NormalDiskChart f U A B) :
    ∃q, InverseDiskChart f U A B q := by
   obtain ⟨e, s, rfl⟩ := m.regular.exists_partialHomeomorph (m.isOpen_left.prod m.isOpen_right)
   let q:=⇑e.symm
   have d:e.target=patchImage ⇑e A B:=by rw [patchImage,←s,e.image_source_eq_target]
   have w : InjectiveRegularOn (⇑e) e.source := s.symm ▸ m.regular
   have v z i : SmoothInverseAt ⇑e q z := ⟨⟨(w.regularAt z i).smoothAt,
       (w.inverts.regularAt _ (e.mapsTo i)).smoothAt, e.eventually_left_inverse i⟩,
         e.symm.eventually_left_inverse (e.mapsTo i)⟩
   refine ⟨q, m, (d ▸ s ▸ e.symm.mapsTo), fun z i => v z (s.symm ▸ i), ?_⟩
   rintro _ ⟨z, i, rfl⟩;exact (v z (s.symm ▸ i)).flip

variable {q : X→RealPlane×RealPlane}

lemma InverseDiskChart.mem_iff (n : InverseDiskChart f U A B q) {x} (u : x ∈ patchImage f A B) :
    x ∉ U ↔ (q x).2 = 0 := by
   have := n.outside_iff _ (n.maps_back x u)
   rwa [(n.inverse_symm x u).toSmoothLeftInverseAt.left_apply] at this

lemma InverseDiskChart.inv_mapsTo (n : InverseDiskChart f U A B q) :
    MapsTo q (patchExterior f A B U) (puncturedProduct A B) :=
     fun _ i => ⟨(n.maps_back _ i.2).1, (n.maps_back _ i.2).2, fun z => (n.mem_iff i.2).mpr z i.1⟩

lemma InverseDiskChart.normalCoordinate (n : InverseDiskChart f U A B q) {x}
    (u : x ∈ patchImage f A B) (v : x ∉ U) :
    NormalCoordinate U (Prod.snd ∘ q) x := by
   have z := n.inverse_symm x u
   exact ⟨z.smoothAt.compWith (SmoothAt.snd _), z.regularAt.surjectiveDeriv.comp z.smoothAt
       (SmoothAt.snd _) (by
     intro w _
     exact ⟨((0,w):RealPlane×RealPlane),by simp [ambientDerivProc]; exact tangent_eq.mp ‹w ∈ _›⟩),
     (n.mem_iff u).mp v, ((show ∀ᶠy in 𝓝 x, y ∈ patchImage f A B from n.toNormalDiskChart.isNormalPatch.isOpen.mem_nhds u).mono
       fun _ i => n.mem_iff i)⟩

lemma IsNormalPatch.normalCoordinate (m : IsNormalPatch U W) {x} (u : x ∈ W) (v : x ∉ U) :
    ∃μ, NormalCoordinate U μ x := by
   obtain ⟨A, B, f, a, rfl⟩ := m
   obtain ⟨q, n⟩ := a.inverseDiskChart
   exact ⟨_, n.normalCoordinate u v⟩

def transverseSlice (f : RealPlane×RealPlane→X) (d : RealPlane) := fun y => f (d, y)

variable {d : RealPlane}

lemma NormalDiskChart.normalSlice_mapsTo (m : NormalDiskChart f U A B) (j : d ∈ A) :
    ContinuousOn (Surgery.transverseSlice f d) (puncturedPlane B) ∧
    MapsTo (Surgery.transverseSlice f d) (puncturedPlane B) (patchExterior f A B U) :=
 ⟨(m.regular.cont.mono puncturedProduct_sub).comp
     (continuous_const.prodMk continuous_id).continuousOn
       (fun _ y => ⟨j, y⟩), fun _ y => m.image ⟨j, y⟩⟩

lemma InverseDiskChart.homotopicOn (m : InverseDiskChart f U A B q) (j : d ∈ A) :
    DifferentialTopology.HomotopicOn id (Surgery.transverseSlice f d ∘Prod.snd∘q)
     (patchExterior f A B U) (patchExterior f A B U) := by
  let g : ℝ×X→RealPlane×RealPlane := fun s => ((1-s.1) • (q s.2).1 + s.1 • d, (q s.2).2)
  have n : MapsTo g (timeInterval×ˢpatchExterior f A B U) (puncturedProduct A B) := by
     intro v i
     exact ⟨m.convex_left (m.inv_mapsTo i.2).1 j (sub_nonneg.mpr i.1.2) i.1.1 (by ring),
       (m.inv_mapsTo i.2).2⟩
  have v : ContinuousOn g (timeInterval×ˢpatchExterior f A B U) := by
     intro y i
     have := (m.inverse_symm _ i.2.2).smoothAt
     apply SmoothAt.cont |> fun l => ContinuousAt.continuousWithinAt ∘ l
     unfold g; fun_prop
  exact ⟨f ∘ g, (m.regular.cont.mono puncturedProduct_sub).comp v n,
        m.toNormalDiskChart.image.comp n,
        fun _ i=>by simp[g,(m.inverse_symm _ i.2).toSmoothLeftInverseAt.left_apply],
        fun _ _=>by simp[g,Surgery.transverseSlice,comp_def],
        fun _ _ _ _ i => i.elim⟩

lemma NormalDiskChart.trivialOnLoops (m : NormalDiskChart f U A B) (j : d ∈ A)
    (h : PathCharacter U H)
    (a : ∃ᶠr in 𝓝[>]0, H (Surgery.transverseSlice f d ∘ squareLoop 0 r) = 1) :
    TrivialOnLoops H (patchExterior f A B U) := by
  obtain ⟨q, n⟩ := m.inverseDiskChart
  have l :
      PathCharacter (puncturedPlane B) (fun p => H (Surgery.transverseSlice f d∘p)) := h.pullback
    (m.normalSlice_mapsTo j).1 ((m.normalSlice_mapsTo j).2.mono (Subset.rfl) inter_subset_left)

  intro p i e
  obtain ⟨g, -, v⟩ := HomotopicOn.conjugate (h.mono (R := patchExterior f A B U) inter_subset_left)
    (n.homotopicOn j) i e.symm
  have r : ContinuousInto ((Prod.snd ∘ q)∘p) (puncturedPlane B) := i.comp_right
    ((fun x (w : x ∈ patchExterior f A B U) => ((n.inverse_symm _ w.2).smoothAt.compWith (SmoothAt.snd _)).cont.continuousWithinAt))
    (fun _ w => (n.inv_mapsTo w).2)
  change H p = g ◩ H (Surgery.transverseSlice f d ∘ ((Prod.snd ∘ q)∘p)) at v
  have k := Pin.trivialOnLoops m.isOpen_right m.zero_mem m.convex_right l a r (by simp [e])
  simp only at k
  rwa[k, map_one] at v

lemma squareLoop_in_exterior {U' : Set X} {p : RealPlane→X} {z : RealPlane}
   (a : SmoothAt p z) (w : U∈𝓝 (p z)) (k : ∀ᶠ t in 𝓝 z, p t ∉ U'→t = z) :
   ∀ᶠr in 𝓝[>]0, ContinuousInto (p∘squareLoop z r) (U'∩U) := by
  let S:={t| SmoothAt p t ∧ p t∈U' ∩ U}
  have j:S∈𝓝[≠]z:=eventually_punctured_iff.mpr <| ((a.eventually.and (a.cont.eventually w)).and k).mono fun _ v u=>
     ⟨v.1.1,not_not.mp <| mt v.2 u,v.1.2⟩
  exact (squareLoop_small j).mono fun _ i =>
     i.comp_right (fun _ v => v.1.cont.continuousWithinAt) fun _ v => v.2

variable {p : RealPlane→X} {z : RealPlane}

lemma InverseDiskChart.transport_sign
 (m : InverseDiskChart f U A B q) (j : d ∈ A) (w : p z ∈ patchImage f A B)(n : p z ∉ U)
 (s : SmoothAt p z) (a : RegularAt ((Prod.snd ∘ q)∘p) z)
 (h : PathCharacter U H) :
 ∀ᶠr in 𝓝[>]0,
   ∃g ∈ transportValues U H (p (squareLoop z r 0)) (f (d, squareLoop 0 r 0)),
       H (p∘squareLoop z r) = g ◩ ((H (transverseSlice f d ∘ squareLoop 0 r)) ^
           (detSign (ambientDeriv ((Prod.snd ∘ q)∘p) z) : ℤ)) := by
  have u := (m.toNormalDiskChart.isNormalPatch.isOpen).mem_nhds w
  have k := m.normalCoordinate w n
  obtain ⟨T, l, i⟩ := a.toImmersionAt.inj
  have v := squareLoop_in_exterior (U' := U) s u
    (((show ∀ᶠ w in 𝓝 z, w ∈ T from l).and (s.cont.eventually k.outside_iff)).mono fun _ y o =>
      i y.1 (mem_of_mem_nhds l) ((y.2.mp o).trans k.zero.symm))
  have c := (m.toNormalDiskChart.normalSlice_mapsTo j).1
  have b := ((m.toNormalDiskChart.normalSlice_mapsTo j).2).mono Subset.rfl inter_subset_left
  have e :=
    squareLoop_detSign (h.pullback c b) (puncture_nhds (m.isOpen_right.mem_nhds m.zero_mem)) a
      k.zero
  filter_upwards[v, e] with r w' l'
  obtain ⟨g, g', E⟩ := HomotopicOn.conjugate (h.mono (R := patchExterior f A B U) inter_subset_left)
       (m.homotopicOn j) w' (by simp [squareLoop_closed])
  obtain ⟨t, t', K⟩ := l'
  exact ⟨g*t, h.chain (transportValues_mono (show patchExterior f A B U ⊆ U from inter_subset_left)
        g')
          (transportValues_pullback_subset c b t'), E.trans ((congr_arg (MulAut.conj g) K).trans (conj_mul ..).symm)⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
