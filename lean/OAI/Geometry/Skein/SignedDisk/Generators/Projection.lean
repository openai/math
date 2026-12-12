import OAI.Geometry.Skein.SignedDisk.Generators.WordRealization

/-!
Small perturbations preserve injective planar projection and the resulting test by endpoint
colorings.
-/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

variable {X : Tangle A B} {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

def xy (x : Space) : TransversePlane := (x.1, x.2.1)

private lemma near_pair {s : J → FramedLocus Space} {x : Space}
    (hx : x ∈ (s 0).support) (h : FramedLocus.LocalEquations s 0 x)
    (m : (s 0).conormal x (0, 0, 1) ≠ 0) :
    ∀ᶠ z : J × Space × Space in 𝓝 (0, x, x),
      z.2.1 ∈ (s z.1).support → z.2.2 ∈ (s z.1).support →
      xy z.2.1 = xy z.2.2 → z.2.1 = z.2.2 := by
  obtain ⟨g, c, n, d⟩ := h
  let u : J × Space := (0, 0, 0, 1)
  let L := fderiv ℝ g (0, x)
  have a : HasStrictFDerivAt g L (0, x) :=
    c.self_of_nhds.hasStrictFDerivAt (by simp)
  have b : 0 < ‖L u‖ := by
    have p : HasFDerivAt (fun y => ((0 : J), y))
        (ContinuousLinearMap.inr ℝ J Space) x := by
      exact (ContinuousLinearMap.inr ℝ J Space).hasFDerivAt
    have v : fiberDeriv g (0, x) = L.comp (ContinuousLinearMap.inr ℝ J Space) :=
      (a.hasFDerivAt.comp x p).fderiv
    rw [← d.self_of_nhds hx, v] at m
    exact norm_pos_iff.mpr m

  have p : ContinuousAt (fun z : J × Space × Space => (z.1,z.2.1)) (0,x,x) := by fun_prop
  have q : ContinuousAt (fun z : J × Space × Space => (z.1,z.2.2)) (0,x,x) := by fun_prop
  filter_upwards [(p.prodMk q).eventually (a.isLittleO.bound (half_pos b)),
    p.eventually n, q.eventually n] with z t f h i k e
  let w := z.2.1.2.2 - z.2.2.2.2
  have eqn : (z.1, z.2.1) - (z.1, z.2.2) = w • u := by
    have m₁ : z.2.1.1 = z.2.2.1 := congrArg (fun x : TransversePlane => x.1) e
    have m₂ : z.2.1.2.1 = z.2.2.2.1 := congrArg (fun x : TransversePlane => x.2) e
    ext <;> simp [m₁, m₂, u, w]
  have s : ‖u‖ = 1 := by norm_num [u,Prod.norm_def]
  rw [f.mp i, h.mp k, sub_self, zero_sub, norm_neg, eqn, map_smul, norm_smul,
    norm_smul, s, mul_one] at t
  have hw : w = 0 := by
    by_contra ne
    linarith [mul_pos (norm_pos_iff.mpr ne) b]
  rw [hw, zero_smul] at eqn
  exact congrArg Prod.snd (sub_eq_zero.mp eqn)

private lemma persist (h : InjectiveProjection X) {f : J → Space → Space}
    (c : ContDiff ℝ ∞ (uncurry f)) (z : f 0 = id)
    {K : Set Space} (a : IsCompact K)
    (r : ∀ j v, v ∉ K → f j v = v)
    (w : ∀ j v, v.1 ∉ Icc (-1) 1 → f j v = v) :
    ∀ᶠ j in 𝓝 (0 : J), InjOn xy (f j ⁻¹' MovieMap.support X.field) := by
  let s := fun j => (fabric X.field).pullback (f j)
  have g (x : Space) : FramedLocus.RegularAt s 0 x :=
    FramedLocus.RegularAt.pullback (r := fun _ => (0 : ℝ)) (smoothNear_of_contDiff contDiff_const) (smoothNear_of_contDiff c)
      (X.regularFamily.regularAt _) (by rw [z, fderiv_id]; exact surjective_id)
  have loc (x y : Space) :
      ∀ᶠ v : J × Space × Space in 𝓝 (0, x, y),
      v.2.1 ∈ (s v.1).support → v.2.2 ∈ (s v.1).support →
      xy v.2.1 = xy v.2.2 → v.2.1 = v.2.2 := by
    by_cases hx : x ∈ (s 0).support
    swap
    · have p : ContinuousAt (fun v : J × Space × Space => (v.1,v.2.1)) (0,x,y) := by fun_prop
      exact (p.eventually ((g x).away hx)).mono fun _ e i => (e i).elim
    by_cases hy : y ∈ (s 0).support
    swap
    · have p : ContinuousAt (fun v : J × Space × Space => (v.1,v.2.2)) (0,x,y) := by fun_prop
      exact (p.eventually ((g y).away hy)).mono fun _ e _ i => (e i).elim

    by_cases e : xy x = xy y
    · have aux {v} (hv : v ∈ (s 0).support) : v ∈ MovieMap.support X.field := by
        change f 0 v ∈ MovieMap.support X.field at hv
        rwa [z] at hv
      cases h.1 (aux hx) (aux hy) e
      refine near_pair hx ((g x).form hx) ?_
      change X.field (f 0 x) (fderiv ℝ (f 0) x (0, 0, 1)) ≠ 0
      rw [z, fderiv_id]
      exact h.2 x (aux hx)
    have d : IsClosed {v : J × Space × Space | xy v.2.1 = xy v.2.2} :=
      isClosed_eq (by unfold xy; fun_prop) (by unfold xy; fun_prop)
    exact (eventually_mem_set.mpr (d.isOpen_compl.mem_nhds
      (show (0, x, y) ∉ _ from e))).mono fun _ d _ _ c => (d c).elim
  have m := a.union (X.slab (-1) 1)
  filter_upwards [UpperCompactAt.near_uniform (p := (0 : J))
    (P := fun j v => v.1 ∈ (s j).support → v.2 ∈ (s j).support →
      xy v.1 = xy v.2 → v.1 = v.2)
    (m.prod m) (fun v _ => loc v.1 v.2)] with j hloc
  intro x hx y hy e
  have eq : x.1 = y.1 := congrArg (fun x : TransversePlane => x.1) e
  by_cases b : x.1 ∈ Icc (-1) 1
  · have aux {v} (hv : v ∈ f j ⁻¹' MovieMap.support X.field) (d : v.1 ∈ Icc (-1) 1) :
        v ∈ K ∪ TangleSupport X := by
      by_cases p : v ∈ K
      · exact .inl p

      rw [mem_preimage, r j _ p] at hv
      exact .inr ⟨hv, d⟩
    exact hloc (x, y) ⟨aux hx b, aux hy (eq ▸ b)⟩ hx hy e
  rw [mem_preimage, w j _ b] at hx
  rw [mem_preimage, w j y (eq ▸ b)] at hy
  exact h.1 hx hy e

lemma InjectiveProjection.exists_injective_isotopy (h : InjectiveProjection X) :
    ∃ g : AmbientIsotopy, InjOn xy (MovieMap.support (g.tangle X 1).field) ∧ (g.tangle X 1).Sharp := by
  obtain ⟨d, l, k⟩ := X.clear_ends
  obtain ⟨Θ, _, _, _, f, c, z, v, ⟨K, b, r⟩, tiny⟩ :=
    ColorExtension.colorExtension_window (L := X.leaf) isOpen_univ (subset_univ _) (X.slab (-d) d) (X.tangleFamily.regularFamily 0)
  let β (x : Θ) (t : ℝ) := weight t • x
  have p : ∀ᶠ x in 𝓝 (0 : Θ), DiffeomorphismFamily (f ∘ β x) := by
    have i : ∀ᶠ x in 𝓝 (0 : Θ), ∀ t ∈ Icc (0 : ℝ) 1, SmoothInvertible (f (t • x)) :=
      UpperCompactAt.near_uniform isCompact_Icc fun t _ => by
        have e : ContinuousAt (fun z : Θ × ℝ => z.2 • z.1) (0, t) :=
          continuousAt_snd.smul continuousAt_fst
        exact e.eventually
          (show ∀ᶠ x in 𝓝 (t • (0 : Θ)), SmoothInvertible (f x) by rw [smul_zero]; exact v)
    exact i.mono fun x w =>
      ⟨fun t => w _ (weight_mem t),
       c.comp (((weight_smooth.comp contDiff_fst).smul contDiff_const).prodMk contDiff_snd)⟩
  have hz := persist h c z b (fun _ _ h => r _ _ fun e => h e.2)
    (fun _ v h => r _ _ fun e => h ⟨((neg_lt_neg l).trans e.1.1.1).le,
      (e.1.1.2.trans l).le⟩)
  obtain ⟨x, n, q, i⟩ :=
    ((mem_closure_iff_frequently.mp (tiny.dense (0 : Θ))).and_eventually (p.and hz)).exists
  let g : AmbientIsotopy := {
    deformation := f ∘ β x
    ambientMotion := q
    pause := fun i => (weight_ends i).mono fun _ h => by
      simp only [comp_apply, β, h, orderedSlices_here (weight_ends i)]
    start := by
      have h : weight (-1) = 0 := orderedSlices_here (weight_ends false)
      simp [β, h, z]
    rel := ⟨d, l, fun _ _ h =>
      r _ _ fun he => h.not_gt (abs_lt.mpr he.1.1)⟩
    compact := ⟨K, b, fun _ _ h => r _ _ fun he => h he.2⟩
  }
  refine ⟨g, ?_, fun u => ?_⟩
  · rw [AmbientIsotopy.field_pullback, show MovieMap.support (pullback (g.deformation 1) X.field) =
        _ ⁻¹' MovieMap.support X.field from
      Set.ext (fun _ => g.support_iff X)]
    have h : weight 1 = 1 := orderedSlices_here (weight_ends true)
    simpa [g, β, h] using i
  rw [AmbientIsotopy.leaf]
  by_cases e : u ∈ Ioo (-d) d
  · have h : weight 1 = 1 := orderedSlices_here (weight_ends true)
    rw [show g.deformation 1 = f x by simp [g, β, h]]
    exact by_contra fun a => n ⟨u, e, a⟩
  · have w : RegularFiber (X.leaf.pullback (g.deformation 1)).curve u :=
      Fiber.regularFiber_pullback (fun _ => r _ _ fun he => e he.1.1)
        (fun _ => (q.invertible 1).smooth.differentiable (by simp) _) (k u e)
    exact FramedCurve.generic_of_regular _ _ (regularFiber_params w).1 (regularFiber_params w).2

lemma compact_tangleSupport (X : Tangle A B) : CompactSpace (TangleSupport X) :=
  isCompact_iff_compactSpace.mp (X.slab _ _)

lemma RepresentsColorings.of_ambient_isotopy {g : AmbientIsotopy} {t : ℝ} {x}
    (h : RepresentsColorings (g.tangle X t) x) : RepresentsColorings X x := by
  let Y := g.tangle X t
  have p := g.ambientMotion.invertible t
  obtain ⟨d, w, r⟩ := g.rel
  have eq (a : Space) (e : a.1 ∉ Icc (-1) 1) : g.deformation t a = a :=
    r t a (w.trans (not_le.mp (fun b => e (abs_le.mp b))))
  have sub (a) : a ∈ TangleSupport Y ↔ g.deformation t a ∈ TangleSupport X := by
    refine and_congr (g.support_iff X) (not_iff_not.mp ⟨fun b => ?_, fun b => ?_⟩)
    · rw [eq _ b]; exact b
    · exact (p.bijective.1 (eq _ b)) ▸ b
  let e : TangleSupport Y ≃ TangleSupport X :=
    (Equiv.ofBijective _ p.bijective).subtypeEquiv sub
  have c : Continuous ⇑e :=
    (p.smooth.continuous.comp continuous_subtype_val).subtype_mk _
  have := compact_tangleSupport Y
  refine h.modelsColorings.homeo c.homeoOfEquivCompactToT2 (v := leftEndpoint X)
    (u := rightEndpoint X)
    (fun i => ?_) (fun i => ?_)

  · have f : Y.source = X.source := Ends.ext (g.ends_w X t)
    apply Subtype.ext
    change g.deformation t (-1, Y.source.pts i) = (-1, X.source.pts i)
    rw [f, r _ _ (by simpa using w)]
  · have f : Y.target = X.target := Ends.ext (g.ends_e X t)
    apply Subtype.ext
    change g.deformation t (1, Y.target.pts i) = (1, X.target.pts i)
    rw [f, r _ _ (by simpa using w)]

lemma planar (X : Tangle A B) (h : InjectiveProjection X) :
    (∃ w, RepresentsColorings X w ∧ AdmitsOrientation A B w) ∧
    (∀ w, RepresentsColorings X w → Nonempty (HomologyIso X.formalComplex
          (webObject .formal w))) := by
  obtain ⟨g, i, k⟩ := h.exists_injective_isotopy
  obtain ⟨_, n⟩ := k.readsWord
  obtain ⟨_, a, b, ⟨f⟩⟩ := modelsColors_of_scan (S := (g.tangle X 1).leaf.curve) i n.reads
  have e := a.representsColorings.of_ambient_isotopy
  refine ⟨⟨_, e, b⟩, fun w s => ?_⟩
  obtain ⟨l⟩ := e.emblem s
  exact ⟨((g.isotopy X).formalIso.trans n.diagramIso.symm).trans (f.trans (label _ l)).iso⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators

/-! Settling is stable under the two placement operations. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

variable {A' B' : OrientedBoundary}

private def RestrictsTo (X : Tangle A B) (Z : Tangle A' B') (a : Subinterval) :=
  ∀ x ∈ Icc a.lo a.hi, (fun v => Z.field (x, v)) = (fun v => a.send X.field (x, v))

namespace RestrictsTo

variable {X : Tangle A B} {Z : Tangle A' B'} {a : Subinterval} (h : RestrictsTo X Z a)

include h

private lemma marks {x} (b : x ∈ Icc a.lo a.hi) {v} :
    (x, v) ∈ MovieMap.support Z.field ↔ (a.read x, v) ∈ MovieMap.support X.field :=
  (show (Z.field (x, v) ≠ 0) ↔ ((a.send X.field) (x, v) ≠ 0) by
    rw [show Z.field (x, v) = _ from congrFun (h x b) v]).trans
    a.support_send

omit h in
private lemma mem_interval (u : TangleSupport X) :
    a.atX u.val.1 ∈ Icc a.lo a.hi :=
  ⟨a.mono.monotone u.2.2.1, a.mono.monotone u.2.2.2⟩

private def slotMap : C(TangleSupport X, TangleSupport Z) where
  toFun u :=
    ⟨(a.atX u.val.1, u.val.2),
      (h.marks (mem_interval u)).mpr (by rw [a.read_at]; exact u.2.1),
      Icc_subset_Icc a.floor a.ceil (mem_interval u)⟩
  continuous_toFun := by unfold Scale.atX; fun_prop

private lemma injective : Injective h.slotMap := by
  intro u v e
  have k : (a.atX u.val.1, u.val.2) = (a.atX v.val.1, v.val.2) :=
    congrArg Subtype.val e
  exact Subtype.ext (Prod.ext (a.mono.injective (congrArg Prod.fst k))
    (Prod.mk.inj k).2)

private lemma range_covers (u : TangleSupport Z) (b : u.val.1 ∈ Icc a.lo a.hi) :
    u ∈ range h.slotMap :=
  ⟨⟨_, (h.marks b).mp u.2.1,
     ⟨a.mono.le_iff_le.mp (b.1.trans (a.at_read _).ge),
       a.mono.le_iff_le.mp ((a.at_read _).le.trans b.2)⟩⟩,
    Subtype.ext (Prod.ext (a.at_read _) rfl)⟩

end RestrictsTo

lemma RepresentsColorings.stack {X : Tangle A B} {Y : Tangle B C} {x y}
    (p : RepresentsColorings X x) (q : RepresentsColorings Y y) (e : X.rightEnd = Y.leftEnd) :
    RepresentsColorings (X.stack Y e .mid) (x.stack y) := by
  let a := AdjacentIntervals.mid
  let Z := X.stack Y e a
  have l : a.left.lo = -1 := by norm_num [a,AdjacentIntervals.mid,AdjacentIntervals.juxtaposed,Subinterval.span,Scale.lo,Scale.hi,Scale.span,Scale.atX]
  have r : a.right.hi = 1 := by norm_num [a,AdjacentIntervals.mid,AdjacentIntervals.juxtaposed,Subinterval.span,Scale.lo,Scale.hi,Scale.span,Scale.atX]
  have g : a.left.hi = a.right.lo := by norm_num [a,AdjacentIntervals.mid,AdjacentIntervals.juxtaposed,Subinterval.span,Scale.lo,Scale.hi,Scale.span,Scale.atX]

  have h : RestrictsTo X Z a.left := fun _ b =>
    funext ((tangle_mate X Y e).left (b.2.trans a.gap))
  have k : RestrictsTo Y Z a.right := fun _ b =>
    funext ((tangle_mate X Y e).right (a.gap.trans b.1))
  have m : Z.source = X.source := Ends.ext (X.stack_w ..)
  have n : Z.target = Y.target := Ends.ext (X.stack_e ..)
  have s : X.target = Y.source := Ends.ext e
  have w : h.slotMap ∘ leftEndpoint X = leftEndpoint Z := funext fun i =>
    Subtype.ext (Prod.ext l (congrArg (fun p : Ends A => p.pts i) m.symm))
  have z : k.slotMap ∘ rightEndpoint Y = rightEndpoint Z := funext fun i =>
    Subtype.ext (Prod.ext r (congrArg (fun p : Ends C => p.pts i) n.symm))
  have weld (i) : h.slotMap (rightEndpoint X i) = k.slotMap (leftEndpoint Y i) :=
    Subtype.ext (Prod.ext g (congrArg (fun p : Ends B => p.pts i) s))
  change ModelsColorings (leftEndpoint Z) (rightEndpoint Z) _
  rw [← w, ← z]
  have := compact_tangleSupport X
  have := compact_tangleSupport Y
  refine p.modelsColorings.stack q.modelsColorings ⟨h.injective, k.injective, ?_, ?_⟩
  · intro u
    rcases le_total u.val.1 a.left.hi with b|b
    · exact .inl (h.range_covers u ⟨l.le.trans u.2.2.1, b⟩)
    · exact .inr (k.range_covers u ⟨g.ge.trans b, u.2.2.2.trans r.ge⟩)

  · rintro ⟨⟨u, v⟩, b⟩ t
    constructor
    · intro d
      have dd : a.left.atX u = a.right.atX t.val.1 :=
        congrArg (fun x => x.val.1) d
      have : u = 1 := b.2.2.antisymm (a.left.mono.le_iff_le.mp
        (a.gap.trans ((RestrictsTo.mem_interval t).1.trans dd.ge)))
      subst u
      have hv : v ∈ MovieMap.support X.target.field :=
        (X.tangleFamily.productEnds.end_hold true 0).mem.mp b.1
      obtain ⟨i, rfl⟩ : v ∈ range X.target.pts := X.target.marked ▸ hv
      exact ⟨i, rfl, k.injective ((weld i).symm.trans d)⟩
    · rintro ⟨i, j, l⟩; rw [← j, ← l]; exact weld _

lemma pts_place (a : PlanarRescaling) {f g : Ends A} (h : g.field = a.dot f.field) :
    g.pts = a.atQ ∘ f.pts :=
  g.identify (fun _ _ l => a.y.mono (f.increasing l))
    (fun i => by rw [h, comp_apply, a.support_dot, a.read_at]; exact f.support_pt i)

lemma RepresentsColorings.place {X : Tangle A B} {x} (p : RepresentsColorings X x)
    (a : PlanarRescaling) :
    RepresentsColorings (X.place a) x := by
  let Y := X.place a
  let e : Space ≃ Space := {
    toFun v := (v.1, a.atQ v.2)
    invFun v := (v.1, a.read v.2)
    left_inv _ := Prod.ext rfl (a.read_at _)
    right_inv _ := Prod.ext rfl (a.at_read _) }
  let f : TangleSupport X ≃ TangleSupport Y := e.subtypeEquiv (fun v => by
    change v ∈ TangleSupport X ↔ (_, _) ∈ TangleSupport _
    refine and_congr ?_ Iff.rfl
    rw [show Y.field = a.strand X.field from rfl, a.support_strand, a.read_at])
  have c : Continuous ⇑f :=
    ((continuous_subtype_val.fst.prodMk
      (a.smooth.continuous.comp continuous_subtype_val.snd))).subtype_mk _
  have := compact_tangleSupport X
  exact p.modelsColorings.homeo c.homeoOfEquivCompactToT2
    (v := leftEndpoint Y) (u := rightEndpoint Y)
    (fun i => Subtype.ext (Prod.ext rfl (congrFun
      (pts_place a (f := X.source) (g := Y.source) rfl) i).symm))
    (fun i => Subtype.ext (Prod.ext rfl (congrFun
      (pts_place a (f := X.target) (g := Y.target) rfl) i).symm))

lemma pts_both {x : Ends A} {y : Ends B} {z : Ends (both A B)}
    (d : Below y₀ x.field y.field) (h : z.field = x.field + y.field) :
    z.pts = Fin.append x.pts y.pts := by
  refine z.identify ?_ ?_
  · unfold both
    dsimp only [StrictMono]
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · refine Fin.addCases (fun j lt => ?_) (fun j _ => ?_)
      · rw [Fin.append_left, Fin.append_left]; exact x.increasing lt
      · rw [Fin.append_left, Fin.append_right]; exact d (x.support_pt i) (y.support_pt j)
    · refine Fin.addCases (fun j lt => ?_) (fun j lt => ?_)
      · change A.n + i.val < j.val at lt
        omega
      · rw [Fin.append_right, Fin.append_right]; exact y.increasing (Nat.lt_of_add_lt_add_left lt)
  · rw [h, d.apart.union]
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [Fin.append_left]; exact Or.inl (x.support_pt i)
    · rw [Fin.append_right]; exact Or.inr (y.support_pt i)

set_option backward.isDefEq.respectTransparency false in
lemma ModelsColorings.side
    {m n j k : ℕ} {d e s : BoundaryDegree}
    {S T U : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    [CompactSpace S] [CompactSpace T] [T2Space U]
    {w : Fin m → S} {z : Fin n → S} {v : Fin j → T} {u : Fin k → T}
    {x : Web a b} {y : Web c d}
    {f : C(S, U)} {g : C(T, U)}
    (p : ModelsColorings w z x) (q : ModelsColorings v u y)
    (h : UnionAlongBoundary f g Empty.elim Empty.elim)
    (l : e = a+c) (r : s = b+d) :

    ModelsColorings (Fin.append (f ∘ w) (g ∘ v)) (Fin.append (f ∘ z) (g ∘ u))
      (x.side y l r) := by
  obtain ⟨α, p⟩ := p
  obtain ⟨β, q⟩ := q
  choose t L R using fun b : (x.side y l r).BinaryColoring =>
    h.sew (α (lo b)) (β (hi b)) (fun i => i.elim)
  have i : Injective t := by
    intro a b e
    exact side_ext (α.injective (by rw [← L, ← L, e]))
      (β.injective (by rw [← R, ← R, e]))
  have j : Surjective t := by
    intro c
    exact ⟨pairColors l r (α.symm (c.comp f)) (β.symm (c.comp g)),
      h.ext (by rw [L, lo_pairColors, Equiv.apply_symm_apply])
        (by rw [R,hi_pairColors,Equiv.apply_symm_apply])⟩
  refine ⟨Equiv.ofBijective t ⟨i, j⟩, fun a => ⟨?_, ?_⟩⟩
  · rw [leftBoundary_side, (p _).1, (q _).1, ← L, ← R, List.ofFn_add]
    simp [Fin.append_right]
  · rw [rightBoundary_side, (p _).2, (q _).2, ← L, ← R, List.ofFn_add]
    simp [Fin.append_right]

lemma RepresentsColorings.pair {X : Tangle A B} {Y : Tangle A' B'} {x y}
    (p : RepresentsColorings X x) (q : RepresentsColorings Y y) (d : X.lower Y) (l r) :
    RepresentsColorings (X.pair Y d) (x.side y l r) := by
  let Z := X.pair Y d

  have m : TangleSupport Z = TangleSupport X ∪ TangleSupport Y := by
    unfold TangleSupport
    rw [show Z.field = X.field + Y.field from rfl, d.apart.union, union_inter_distrib_right]
  let i : TangleSupport X ⊆ TangleSupport Z := m.symm ▸ subset_union_left
  let j : TangleSupport Y ⊆ TangleSupport Z := m.symm ▸ subset_union_right
  let f : C(TangleSupport X, TangleSupport Z) := ⟨_, continuous_inclusion i⟩
  let g : C(TangleSupport Y, TangleSupport Z) := ⟨_, continuous_inclusion j⟩
  have a : Z.source.pts = Fin.append X.source.pts Y.source.pts :=
    pts_both (Below.edge d _) rfl
  have b : Z.target.pts = Fin.append X.target.pts Y.target.pts :=
    pts_both (Below.edge d _) rfl
  have w : leftEndpoint Z = Fin.append (f ∘ leftEndpoint X) (g ∘ leftEndpoint Y) := by
    funext t
    refine Fin.addCases (fun s => ?_) (fun s => ?_) t
    · rw [Fin.append_left]
      exact Subtype.ext (Prod.ext rfl ((congrFun a _).trans (Fin.append_left ..)))
    · rw [Fin.append_right]
      exact Subtype.ext (Prod.ext rfl ((congrFun a _).trans (Fin.append_right ..)))
  have z : rightEndpoint Z = Fin.append (f ∘ rightEndpoint X) (g ∘ rightEndpoint Y) := by
    funext t
    refine Fin.addCases (fun s => ?_) (fun s => ?_) t
    · rw [Fin.append_left]
      exact Subtype.ext (Prod.ext rfl ((congrFun b _).trans (Fin.append_left ..)))
    · rw [Fin.append_right]
      exact Subtype.ext (Prod.ext rfl ((congrFun b _).trans (Fin.append_right ..)))
  have := compact_tangleSupport X
  have := compact_tangleSupport Y

  change ModelsColorings (leftEndpoint Z) (rightEndpoint Z) _
  rw [w, z]
  refine p.modelsColorings.side q.modelsColorings ⟨inclusion_injective i, inclusion_injective j, ?_,
      ?_⟩ l r
  · rintro ⟨x, h⟩
    match (m ▸ h : x ∈ TangleSupport X ∪ TangleSupport Y) with
    | .inl hx => exact .inl ⟨⟨_,hx⟩,rfl⟩
    | .inr hx => exact .inr ⟨⟨_,hx⟩,rfl⟩
  · rintro ⟨x, h⟩ ⟨y, k⟩
    refine ⟨fun e => ?_, fun ⟨i, _⟩ => i.elim⟩
    have : x = y := congrArg Subtype.val e
    subst y
    exact (d.apart h.1 k.1).elim

lemma PlanarFramed.pair {X : Tangle A B} {Y : Tangle A' B'}
    (p : PlanarFramed X) (q : PlanarFramed Y) (d : X.lower Y) : PlanarFramed (X.pair Y d) := by
  unfold PlanarFramed Generators.Blackboard
  rw [show (X.pair Y d).field = X.field + Y.field from rfl, d.apart.union]
  refine ⟨fun v => Or.rec (p.1 v) (q.1 v), fun v m => ?_⟩
  rcases m with m|m
  · rw [d.apart.fst m]; exact p.2 _ m
  · rw [d.apart.snd m]; exact q.2 _ m

end

end OAI.Geometry.Skein.SignedDisk.Generators
