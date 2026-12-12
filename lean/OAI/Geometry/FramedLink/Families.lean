import OAI.Geometry.FramedLink.LinkCharge
import OAI.Geometry.Skein.FramedCurve.Reframing
import OAI.Topology.GermGluing

/-!
Tubular framings persist locally in a smooth family of embedded strands. Local constancy along the
family transports the framed-link invariant.
-/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

lemma clockwiseQuarterTurn_up : PositiveDet clockwiseQuarterTurn := by
  rw [PositiveDet, det_wedge]
  change 0 < (0 : ℝ)*(-0) - (-1)*1
  norm_num

lemma d_clockwiseQuarterTurn (v) :
    derivAt (Skein.TangleCategory.Euclidean 2) (Skein.TangleCategory.Euclidean 2)
      clockwiseQuarterTurn v = clockwiseQuarterTurn := by
  refine (smoothAt_id.d_post clockwiseQuarterTurn (Skein.TangleCategory.Euclidean
        2).atlas.dim).trans ?_
  rw [d_id]; rfl

lemma positive_clockwiseQuarterTurn :
    Manifold.Orientation.PreservesOrientation (Manifold.Collars.euclidean 2).orientation
      (Manifold.Collars.euclidean 2).orientation clockwiseQuarterTurn := by
  refine Manifold.Orientation.positive_of fun v => ?_
  have s :
      SmoothAt (Skein.TangleCategory.Euclidean 2) (Skein.TangleCategory.Euclidean 2)
        clockwiseQuarterTurn v :=
    smoothAt_id.post _ clockwiseQuarterTurn.contDiff _
  apply s.positive_iff.mpr
  rw [d_clockwiseQuarterTurn]
  exact (OrientedIso.iff_pos (Skein.TangleCategory.Euclidean 2).atlas.dim).mpr
    clockwiseQuarterTurn_up

lemma clockwiseQuarterTurn_bij : Bijective clockwiseQuarterTurn :=
  bij_planeEnd clockwiseQuarterTurn_up.ne'

variable {M : Manifold.Collars.OrientedManifold 3} {Z : Type*} {I : Frame M.toOpenManifold → Z}
  {p : CrossingModel}

lemma InvarianceLaws.change (te : InvarianceLaws M univ p I) {f : Circle → M.X}
    {e : ℝ → Circle} (pos : Manifold.Orientation.PreservesOrientation
        Manifold.Orientation.realOrientation Manifold.Orientation.circleOrientation e)
      (inj : Injective e)
    {w v : Frame M.toOpenManifold} (hw : CompactFraming M.toOpenManifold w)
      (hv : CompactFraming M.toOpenManifold v)
    (cw : OrientedLoop M.orientation w f) (cv : OrientedLoop M.orientation v f)
    (same : Skein.TangleCategory.support v = Skein.TangleCategory.support w)
    (off : EqOn w v ((f ∘ e) '' {x | |x| < 1/2})ᶜ) :
    I w = I v := by
  have n : {y | y ∈ Skein.TangleCategory.support w → y ∈ range f} ∈ 𝓝ˢ (range f) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro _ ⟨t, rfl⟩
    have k : ∀ᶠ y in 𝓝[Skein.TangleCategory.support w] f t, y ∈ range f := by
      rw [← cw.trace hw]
      exact eventually_map.mpr (.of_forall fun _ => mem_range_self _)
    exact eventually_nhdsWithin_iff.mp k
  obtain ⟨d, between, mid, normal⟩ := cw.place_solidTorus hw n
  have tc : TubularChart M.orientation f d.f := ⟨mid, fun _ => d.preservesOrientation.pointwise _⟩
  let j : BoxCoord → Circle × DiskVec := Prod.map e clockwiseQuarterTurn ∘ Prod.swap
  have q : Manifold.Orientation.PreservesOrientation boxOrientation tubeOrientation j :=
    (Manifold.Orientation.positive_swap_tail_head (Manifold.Collars.euclidean 2).orientation Manifold.Orientation.realOrientation).comp (pos.leftProd positive_clockwiseQuarterTurn)
  let g := d.f ∘ j
  have a : OrientedBoxIn M univ 2 g :=
    ⟨by norm_num, fun x _ => (q.pointwise x).comp (d.preservesOrientation.pointwise _),
      (d.inj.comp ((inj.prodMap clockwiseQuarterTurn_bij.1).comp Prod.swap_injective)).injOn, fun _ _ => trivial⟩
  have axis (x : ℝ) : j (0, x) = (e x, 0) := Prod.ext rfl (map_zero _)
  have act (z : BoxCoord) (u) :
      (derivAt smoothBox SolidTorusChart j z u).2 = clockwiseQuarterTurn u.1 := by
    have s : SmoothAt smoothBox SolidTorusChart j z := LocalDiffeoAt.smoothAt (q.regular z)
    have k := (smoothAt_snd (A := smoothCircle) (B := Skein.TangleCategory.Euclidean 2)).d_comp s
    change derivAt smoothBox (Skein.TangleCategory.Euclidean 2) (clockwiseQuarterTurn ∘
        Prod.fst) z = _ at k
    erw [d_snd, (smoothAt_fst (A := Skein.TangleCategory.Euclidean 2) (B := R) (z := z)).d_post
        clockwiseQuarterTurn (Skein.TangleCategory.Euclidean 2).atlas.dim,
      d_fst] at k
    exact DFunLike.congr_fun k.symm u
  let note := fun (W : Frame M.toOpenManifold) (x : ℝ) =>
    (accent d.f W (e x)).comp clockwiseQuarterTurn
  have card {W : Frame M.toOpenManifold} (c : OrientedLoop M.orientation W f)
      (r : Skein.TangleCategory.support W = Skein.TangleCategory.support w) :
      FramedStrands M 2 g W straightStrand (fun _ => note W) := by
    constructor
    · rintro ⟨⟩ x _ u
      have s : SmoothAt smoothBox SolidTorusChart j (0, x) := LocalDiffeoAt.smoothAt (q.regular _)
      have sd : SmoothAt SolidTorusChart M.toOpenManifold d.f (j (0, x)) :=
        LocalDiffeoAt.smoothAt (d.preservesOrientation.regular _)
      change pullFrame smoothBox (d.f ∘ j) W (0, x) u = _
      rw [← s.pullFrame_comp sd, pullFrame_eq, axis, (tc.head.mp (c.head _)).2]
      change _ = note W x (u.1 - u.2 • deriv (fun _ : ℝ => (0 : DiskVec)) _)
      rw [deriv_const, smul_zero, sub_zero]
      exact congrArg (accent d.f W (e x)) (act _ u)
    · intro z _ h
      suffices W (g z) = 0 by rw [pullFrame_eq,this]; rfl
      apply zero_of_off
      rw [r]
      intro mem
      obtain ⟨t, k⟩ := between (mem_range_self (j z)) mem
      exact h () (clockwiseQuarterTurn_bij.1
        ((congrArg Prod.snd (d.inj ((mid t).trans k))).symm.trans (map_zero _).symm))
  have ink : note w = fun _ => clockwiseQuarterTurn := by
    funext x
    unfold note accent
    rw [normal]; rfl
  refine te.framingTwist a hw hv ?_ ?_ (by have m := card cw rfl; rw [ink] at m; exact m) (card cv same)
  · intro y hy
    apply off
    rintro ⟨x, hx, rfl⟩
    refine hy ⟨(0, x), ⟨?_, hx.trans (by norm_num)⟩,
      (congrArg d.f (axis x)).trans (mid _)⟩
    change ‖(0 : DiskVec)‖ < 1; simp
  · have re := tc.frameLoop cv hv
    refine ⟨contMDiff_iff_contDiff.mp (fun x =>
      (smoothAt_after ((LocalDiffeoAt.smoothAt (pos.regular x)).comp_smoothMap (re.smoothAt _))
        (smoothAt_const (A := R) (B := planeEndSpace) clockwiseQuarterTurn)).atPoint), fun x => (re.up _).after clockwiseQuarterTurn_up, ?_⟩
    intro x hx
    filter_upwards [continuous_abs.continuousAt
      (lt_mem_nhds (show 1/2 < |x| by linarith))] with y hy
    have eq : w (f (e y)) = v (f (e y)) := off (by
      rintro ⟨x', hx', k⟩
      obtain rfl := inj (cw.inj k)
      exact not_le_of_gt (show 1/2 < |x'| from hy) (show |x'| < 1/2 from hx').le)
    refine Eq.trans ?_ (congrFun ink y)
    unfold note accent
    rw [pullFrame_eq, pullFrame_eq, mid, eq]

/-- Positive short coordinates. -/
lemma exists_circle_chart (z : Circle) :
    ∃ e, Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation e ∧ Injective e ∧ e 0 = z := by
  obtain ⟨w, _, rfl⟩ := spin_bij.surjOn (mem_univ z)
  let j (x : ℝ) := Real.arctan x / 4 + w
  have p :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation j :=
    Manifold.Orientation.positive_real ((Real.contDiff_arctan.div_const _).add contDiff_const) fun x => by
      rw [(((Real.hasDerivAt_arctan x).div_const 4).add_const w).deriv]
      positivity
  refine ⟨spin ∘ j, p.comp spin_positive, ?_, by simp [j]⟩
  intro x y eq
  have wt (a b) : j a < j b + 1 := by
    dsimp [j]
    linarith [Real.arctan_lt_pi_div_two a,
      Real.neg_pi_div_two_lt_arctan b, Real.pi_le_four]
  obtain ⟨n, h⟩ := spin_eq.mp eq
  have l : -1 < n := by
    exact_mod_cast (show (-1 : ℝ) < n by linarith [wt y x])
  have u : n < 1 := by
    exact_mod_cast (show (n : ℝ) < 1 by linarith [wt x y])
  have : n = 0 := by omega
  apply Real.arctan_strictMono.injective
  simpa [j, this] using h

lemma TubularFraming.circuit_of_embedding {A : Manifold.Collars.OrientedManifold 1} {f g w}
    (h : TubularFraming A M f g w)
    {j} (pos : Manifold.Orientation.PreservesOrientation Manifold.Orientation.circleOrientation
        A.orientation j) (inj : Injective j) :
    OrientedLoop M.orientation w (f ∘ j) := by
  obtain ⟨d, u, b⟩ := h.framedComponent pos
  have tc : TubularChart M.orientation (f ∘ j) d := ⟨fun x => (u x).val, fun x => (u x).positive⟩
  refine ⟨tc.smoothAt_center, h.inj.comp inj, fun t => tc.head.mpr ?_⟩
  have eq : accent d w t = 1 := by erw [accent,b]; rfl
  erw [eq, b]
  exact ⟨PositiveDet.one, rfl⟩

/-! Changes extend across unions. -/

variable {A : Manifold.Collars.OrientedManifold 1} {f : A.X → M.X}

def IndependentOn (I : Frame M.toOpenManifold → Z) (A : Manifold.Collars.OrientedManifold 1)
    (f : A.X → M.X) (s : Set A.X) :
    Prop :=
  ∀ ⦃g h w v⦄, TubularFraming A M f g w → TubularFraming A M f h v →
    (∀ x ∉ s, g =ᶠ[𝓝 (x, 0)] h) → I w = I v

lemma IndependentOn.empty : IndependentOn I A f ∅ := by
  intro g h w v u p e
  congr 1
  funext y
  by_cases m : y ∈ range f
  · obtain ⟨x,rfl⟩ := m; exact u.match p (e x id)
  rw [u.off m, p.off m]

variable [CompactSpace A.X]

lemma IndependentOn.union {s t : Set A.X} (s' : IsOpen s) (t' : IsOpen t)
    (j : IndependentOn I A f s) (k : IndependentOn I A f t) :
    IndependentOn I A f (s ∪ t) := by
  intro g h w v u p e
  let root := (0 : DiskVec)
  obtain ⟨G, a, b⟩ := Topology.GermGluing.pair
    (s'.isClosed_compl.prod (isClosed_singleton (x := root)))
    (t'.isClosed_compl.prod (isClosed_singleton (x := root)))
    (f := g) (g := h)
    (mem_nhdsSet_iff_forall.mpr (by
      rintro ⟨x, _⟩ ⟨⟨xs, rfl⟩, xt, _⟩
      exact e x (fun hx => hx.elim xs xt)))
  have ca (x) (n : x ∉ s) : g =ᶠ[𝓝 (x, 0)] G := a.symm.filter_mono (nhds_le_nhdsSet ⟨n, rfl⟩)
  have cb (x) (n : x ∉ t) : h =ᶠ[𝓝 (x, 0)] G := b.symm.filter_mono (nhds_le_nhdsSet ⟨n, rfl⟩)
  obtain ⟨L, all, use⟩ :=
    tube_extend (productOrientation A) M.orientation isCompact_univ
      (fun x _ => u.injectiveImmersion.imm x)
    (s'.isClosed_compl.union t'.isClosed_compl) (subset_univ _) (g := G) (by
      rintro x (a|b)
      · exact (u.band x).congr (ca x a)
      · exact (p.band x).congr (cb x b))
  have q := IsTubular.tubularFraming (fun x => all x trivial) u.inj
  exact (j u q fun x n => (ca x n).trans (use x (.inl n))).trans
    (k p q fun x n => (cb x n).trans (use x (.inr n))).symm

def CoveredByCircles (A : Manifold.Collars.OrientedManifold 1) : Prop :=
  ∀ x : A.X, ∃ j, Manifold.Orientation.PreservesOrientation Manifold.Orientation.circleOrientation
    A.orientation j ∧ Injective j ∧ x ∈ range j

lemma circles_coveredByCircles (ι : Type) [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι] :
    CoveredByCircles (circles ι) := by
  rintro ⟨i, x⟩
  exact ⟨_, copies_enter orientedCircle i, fun _ _ h => congrArg Prod.snd h, x, rfl⟩

lemma InvarianceLaws.independentOn (te : InvarianceLaws M univ p I) (r : CoveredByCircles A) :
    IndependentOn I A f univ := by
  suffices ∃ t, univ ⊆ t ∧ IsOpen t ∧ IndependentOn I A f t by simpa using this
  refine isCompact_univ.induction_on (p := fun s => ∃ t, s ⊆ t ∧ IsOpen t ∧ IndependentOn I A f t)
    ⟨_, Subset.rfl, isOpen_empty, .empty⟩ ?_ ?_ ?_
  · rintro _ _ sub ⟨t, u, h⟩
    exact ⟨t, sub.trans u, h⟩
  · rintro _ _ ⟨s, u, o, j⟩ ⟨t, v, m, k⟩
    exact ⟨_, union_subset_union u v, o.union m, .union o m j k⟩
  intro x _
  obtain ⟨j, pos, inj, z, rfl⟩ := r x
  obtain ⟨e, pe, ie, rfl⟩ := exists_circle_chart z
  let t := (j ∘ e) '' {y | |y| < 1/2}
  have o : IsOpen t := LocalDiffeoAt.isOpen_image _
    (isOpen_lt continuous_abs continuous_const)
    (fun _ _ => (pe.comp pos).regular _)
  refine ⟨t, mem_nhdsWithin_of_mem_nhds (o.mem_nhds ⟨0, by norm_num, rfl⟩), t, Subset.rfl, o, ?_⟩
  intro g h w v u l off
  apply te.change pe ie u.tidy l.tidy (u.circuit_of_embedding pos inj)
    (l.circuit_of_embedding pos inj)
    (l.supp.trans u.supp.symm)
  intro y hy
  by_cases m : y ∈ range f
  · obtain ⟨x, rfl⟩ := m
    refine u.match l (off x ?_)
    rintro ⟨a, h, rfl⟩
    exact hy ⟨a, h, rfl⟩
  rw [u.off m, l.off m]

lemma InvarianceLaws.independent (te : InvarianceLaws M univ p I) (r : CoveredByCircles A)
    {g h w v} (u : TubularFraming A M f g w) (l : TubularFraming A M f h v) :
    I w = I v := te.independentOn r u l (by simp)

/-! Locally constant value in regular motion. -/

open Classical in

def value (I : Frame M.toOpenManifold → Z) (A : Manifold.Collars.OrientedManifold 1)
    [CompactSpace A.X]
    (f : A.X → M.X) :=
  if h : InjectiveImmersion A M f then I (inducedFrame A M h.exists_tube.choose)
  else I 0

lemma InvarianceLaws.read (te : InvarianceLaws M univ p I) (r : CoveredByCircles A) {g w}
    (h : TubularFraming A M f g w) : value I A f = I w := by
  rw [value, dite_eq_left h.injectiveImmersion]
  exact te.independent r (h.injectiveImmersion.exists_tube.choose_spec.tubularFraming h.inj) h

variable {k : ℕ} {P : OpenManifold k} {J : P.X → A.X → M.X} {t : P.X}

/-- Smooth family, specified at one immersed slice. -/
structure ImmersionFamily (P : OpenManifold k) (A : Manifold.Collars.OrientedManifold 1)
    (M : Manifold.Collars.OrientedManifold 3)
    (J : P.X → A.X → M.X) (t : P.X) : Prop where
  smooth (x) : SmoothAt (P.prod A.toOpenManifold) M.toOpenManifold (uncurry J) (t, x)
  imm (x) : ImmersionAt A.toOpenManifold M.toOpenManifold (J t) x

namespace ImmersionFamily

theorem near (s : ImmersionFamily P A M J t) : ∀ᶠ u in 𝓝 t, ImmersionFamily P A M J u := by
  have k : ∀ᶠ u in 𝓝 t, ∀ x ∈ univ,
      ImmersionAt (P.prod A.toOpenManifold) (P.prod M.toOpenManifold) («over» (uncurry J)) (u, x) ∧
      SmoothAt (P.prod A.toOpenManifold) M.toOpenManifold (uncurry J) (u, x) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      (imm_over (s.smooth x) (s.imm x)).near.and (s.smooth x).near
  exact k.mono fun u hu => ⟨fun x => (hu x trivial).2, fun x => imm_slice (hu x trivial).1⟩

lemma pairs (s : ImmersionFamily P A M J t) (G : P.X → A.X → A.X → Prop)
    (good : ∀ x y, J t x = J t y → x ≠ y →
      ∀ᶠ z : P.X × A.X × A.X in 𝓝 (t, x, y),
        J z.1 z.2.1 = J z.1 z.2.2 → G z.1 z.2.1 z.2.2) :
    ∀ᶠ u in 𝓝 t, ∀ x y, x ≠ y → J u x = J u y → G u x y := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun u (z : A.X × A.X) =>
      z.1 ≠ z.2 → J u z.1 = J u z.2 → G u z.1 z.2) ?_).mono
      (fun _ q x y => q (x, y) trivial)
  rintro ⟨x, y⟩ _
  have a : Tendsto (fun z : P.X × A.X × A.X => (z.1, z.2.1)) (𝓝 (t, x, y)) (𝓝 (t, x)) :=
    (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have b : Tendsto (fun z : P.X × A.X × A.X => (z.1, z.2.2)) (𝓝 (t, x, y)) (𝓝 (t, y)) :=
    (continuous_fst.prodMk continuous_snd.snd).continuousAt
  by_cases h : J t x = J t y
  · by_cases e : x = y
    · subst y
      obtain ⟨_, n, i⟩ := (imm_over (s.smooth x) (s.imm x)).local_inj
      filter_upwards [a n, b n] with _ l r hx hd
      exact (hx (congrArg Prod.snd (i l r (Prod.ext rfl hd)))).elim
    exact (good x y h e).mono fun _ k _ => k
  filter_upwards [((s.smooth x).continuous.tendsto.comp a).prodMk_nhds
    ((s.smooth y).continuous.tendsto.comp b)
    ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)]
    with _ k _ hd
  exact (k hd).elim

lemma injectiveImmersion (s : ImmersionFamily P A M J t) (inj : Injective (J t)) :
    ∀ᶠ u in 𝓝 t, InjectiveImmersion A M (J u) := by
  filter_upwards [s.near, s.pairs (fun _ _ _ => False)
    (fun _ _ e ne => (ne (inj e)).elim)] with u r w
  exact ⟨r.imm, fun x y h => not_ne_iff.mp fun n => w x y n h⟩

/-- Extend any tube locally in the family, via a Euclidean envelope. This step does not need
embedded slices. -/
lemma tubeMap (s : ImmersionFamily P A M J t) {g} (b : IsTubular A M (J t) g) :
    ∃ G : P.X → TubeMap A M,
      (∀ x, g =ᶠ[𝓝 (x, 0)] G t) ∧
      ∀ᶠ u in 𝓝 t, IsTubular A M (J u) (G u) ∧
        ∀ x, SmoothAt (P.prod (normalBundle A)) M.toOpenManifold (uncurry G) (u, x, 0) := by
  cases isEmpty_or_nonempty M.X
  · exact ⟨fun _ => g, fun _ => .rfl, .of_forall fun _ =>
      ⟨fun x => isEmptyElim (J t x), fun x => isEmptyElim (J t x)⟩⟩
  obtain ⟨v⟩ := EuclideanRetraction.exists_euclideanRetraction (M := M.toOpenManifold)
    (isCompact_range (continuous_iff_continuousAt.mpr fun x => (s.imm x).continuous))
  let G (u : P.X) (z : A.X × DiskVec) :=
    v.drop (v.lift (g z) - v.lift (J t z.1) + v.lift (J u z.1))
  have e (x) : g =ᶠ[𝓝 (x, 0)] G t := by
    unfold G
    simp only [sub_add_cancel]
    exact ((b x).smoothAt.continuous.eventually
      (v.round _ ((b x).val.symm ▸ mem_range_self x)).symm)
  let good (u) (x) :=
    SmoothAt (P.prod (normalBundle A)) M.toOpenManifold (uncurry G) (u, x, 0) ∧
    Manifold.Orientation.PreservesOrientationAt (productOrientation A) M.orientation (G u) (x, 0) ∧ G u (x, 0) = J u x
  suffices ∀ᶠ u in 𝓝 t, ∀ x ∈ univ, good u x from
    ⟨G, e, this.mono fun u r =>
      ⟨fun x => ⟨(r x trivial).2.1, .of_forall fun y => (r y trivial).2.2⟩,
        fun x => (r x trivial).1⟩⟩
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro x _
  have k : SmoothAt (P.prod (normalBundle A)) M.toOpenManifold (uncurry G) (t, x, 0) := by
    have p := smoothAt_fst (A := P) (B := normalBundle A) (z := (t, x, 0))
    have q := smoothAt_snd (A := P) (B := normalBundle A) (z := (t, x, 0))
    refine (((q.comp_smoothMap ((b x).smoothAt.comp_smoothMap (v.smooth_lift _))).sub
      (q.fst.comp_smoothMap ((s.imm x).smoothAt.comp_smoothMap (v.smooth_lift _)))).add
      ((p.pair q.fst).comp_smoothMap ((s.smooth x).comp_smoothMap (v.smooth_lift _)))).comp_smoothMap ?_
    dsimp only [uncurry, comp_apply]
    rw [sub_add_cancel, (b x).val]
    exact v.smooth_drop _ (mem_range_self _)
  have c : Tendsto (fun z : P.X × A.X => (z.1, z.2, (0 : DiskVec))) (𝓝 (t, x)) (𝓝 (t, x, 0)) :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt
  filter_upwards [c.eventually k.near,
    c.eventually (k.near_positive ((b x).positive.germ (e x))),
    (s.smooth x).continuous.eventually (v.round _ (mem_range_self x))]
    with z hs hp eq
  refine ⟨hs, hp, ?_⟩
  unfold G
  rw [(b _).val, sub_self, zero_add]
  exact eq

end ImmersionFamily

lemma InvarianceLaws.localEq (te : InvarianceLaws M univ p I) (r : CoveredByCircles A)
    {J : ℝ → A.X → M.X} {t : ℝ} (s : ImmersionFamily R A M J t) (inj : Injective (J t)) :
    ∀ᶠ u in 𝓝 t, value I A (J u) = value I A (J t) := by
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)
  obtain ⟨_, b⟩ := InjectiveImmersion.exists_tube ⟨s.imm, inj⟩
  obtain ⟨G, _, e⟩ := s.tubeMap b
  let w (q) := inducedFrame A M (G q)
  have ev : ∀ᶠ q in 𝓝 t, TubularFraming A M (J q) (G q) (w q) ∧
      ∀ x, SmoothAt (R.prod (normalBundle A)) M.toOpenManifold (uncurry G) (q, x, 0) :=
    (e.and (s.injectiveImmersion inj)).mono fun _ h => ⟨h.1.1.tubularFraming h.2.inj, h.1.2⟩
  obtain ⟨d, dp, h⟩ := Metric.mem_nhds_iff.mp ev
  filter_upwards [Metric.ball_mem_nhds t dp] with u hu
  let l (v : ℝ) := (1-v) • u + v • t
  have m (v) (k : v ∈ seg) : l v ∈ Metric.ball t d :=
    convex_ball _ _ hu (Metric.mem_ball_self dp) (sub_nonneg.mpr k.2) k.1
      (sub_add_cancel _ _)
  rw [te.read r (h hu).1, te.read r (h (Metric.mem_ball_self dp)).1]
  have sl (v) : SmoothAt R R l v :=
    smoothAt_of_global ((show ContDiff ℝ ∞ l by unfold l; fun_prop).contMDiff) v
  have family : CompactFamily R M.toOpenManifold seg (w ∘ l) :=
    framingFamily R compact_seg (j := J ∘ l) (u := G ∘ l)
      (fun v k => (h (m v k)).1)
      (fun v k x => (((smoothAt_fst (A := R) (B := normalBundle A) (z := (v, x, 0))).comp_smoothMap
        (sl v)).pair smoothAt_snd).comp_smoothMap ((h (m v k)).2 x))
  have eq := te.motion (w ∘ l) family
  change I (w (l 0)) = I (w (l 1)) at eq
  simpa [l] using eq

lemma propagate {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f : X → Z}
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, f y = f x)
    {a b} (ha : a ∈ s) (hb : b ∈ s) : f a = f b := by
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have k : IsLocallyConstant (fun x : s => f x) := by
    intro t
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have c : Tendsto (Subtype.val : s → X) (𝓝 x) (𝓝[s] x.val) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_subtype_val.continuousAt, .of_forall fun x => x.prop⟩
    exact (c.eventually (h x x.prop)).mono fun y e =>
      show f y ∈ t from e.symm ▸ hx
  exact k.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

lemma InvarianceLaws.slide (te : InvarianceLaws M univ p I) (r : CoveredByCircles A)
    {J : ℝ → A.X → M.X} {s : Set ℝ} (conn : IsPreconnected s)
    (sm : ∀ t ∈ s, ImmersionFamily R A M J t)
    (inj : ∀ t ∈ s, Injective (J t))
    {a b} (ha : a ∈ s) (hb : b ∈ s) :
    value I A (J a) = value I A (J b) :=
  propagate conn (f := fun u => value I A (J u))
    (fun t ht => (te.localEq r (sm t ht) (inj t ht)).filter_mono nhdsWithin_le_nhds)
    ha hb

/-- To propagate across events, it suffices that regular slices have a common value near each
parameter, and are dense (even in the ambient parameter space at the boundary). -/
lemma frequent_propagate {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) (ok : X → Prop) {f : X → Z}
    (often : ∀ x ∈ s, ∃ᶠ y in 𝓝 x, ok y)
    (h : ∀ x ∈ s, ∃ z, ∀ᶠ y in 𝓝 x, ok y → f y = z)
    {a b} (ha : a ∈ s) (hb : b ∈ s) (ka : ok a) (kb : ok b) :
    f a = f b := by
  classical
  let g (x : X) := if hx : x ∈ s then (h x hx).choose else f x
  have eq (x) (hx : x ∈ s) : ∀ᶠ y in 𝓝 x, ok y → f y = g x := by
    unfold g; rw [dite_eq_left hx]; exact (h x hx).choose_spec
  rw [(eq a ha).self_of_nhds ka, (eq b hb).self_of_nhds kb]
  refine propagate hs ?_ ha hb
  intro x hx
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [(eq x hx).eventually_nhds] with y k hy
  obtain ⟨_, m, u, v⟩ := ((often y hy).and_eventually ((eq y hy).and k)).exists
  exact (u m).symm.trans (v m)

end

end OAI.Geometry.FramedLink
