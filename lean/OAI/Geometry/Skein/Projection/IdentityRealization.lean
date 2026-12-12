import OAI.Geometry.Skein.Projection.DiagramIsotopy

/-!
Recover the crossing diagram, its signs and its branch orientations from a framed curve.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

def CrossingPairs(S:Set Space):Set PointPair:={j| j.1∈S ∧ j.2∈S ∧ j.1.1=j.2.1 ∧
 j.1.2.1 = j.2.2.1 ∧ j.1.2.2 < j.2.2.2}

def singularValues(S:OrientedCurve):Set ℝ:={x| ¬RegularFiber S x}

lemma ReadsStates.defects {S : OrientedCurve} {f s l r} {A B : OrientedBoundary} {w : Word A B}
    (h : ReadsStates S f l r w s) : (singularValues S∩Icc l r).Finite := by
 induction h with
 | box a=>
   cases a
   · rename_i w _ _ _
     exact finite_empty.subset fun x z => (z.1 ⟨_, _, w.sorted_on_Icc z.2⟩).elim
   rename_i j _ _ _ _ _
   exact (finite_singleton _).subset fun x z =>
     j.unique_singular z.2 z.1
 | chain a b m n=>
    rw [←Icc_union_Icc_eq_Icc a.ends.1.le b.ends.1.le, inter_union_distrib_left];exact m.union n

lemma singularValues_bound(S : OrientedCurve) {x} (h : x ∈ singularValues S) :
    x ∈ (Prod.fst '' S.support) := by
 by_contra! m
 have t : S.fiber x=∅:=Set.eq_empty_of_forall_notMem fun _ i => m ⟨_, i, rfl⟩
 exact h ⟨emptyBoundary, default, by rw [t]; change ∅=range (_ : Fin 0→TransversePlane);simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedCurve} {p : J}

lemma GenericFiberAt.defects (h : ∀x, GenericFiberAt σ p x) (d : IsCompact (σ p).support) :
    (singularValues (σ p).curve).Finite := by
 obtain ⟨l, m⟩ := (d.image continuous_fst).bddBelow
 obtain ⟨r, t⟩ := (d.image continuous_fst).bddAbove
 obtain ⟨_, _, _, _, g⟩ := stable_coloredReading (curves σ) (p := p)
    (l := l-1) (r := max r l +1) (by linarith[le_max_right r l])
    (not_not.mp fun y => (show l-1 < l by linarith).not_ge (m (singularValues_bound _ y)))
    (not_not.mp fun y => (show r < max r l+1 by linarith [le_max_left r l]).not_ge (t (singularValues_bound _ y)))
    (fun x _ => (h _).generic_event) (fun _ => false) (fun _ _ => continuousAt_const)
 exact g.self_of_nhds.1.defects.subset fun x q =>
     ⟨q, (sub_le_self _ (by linarith)).trans (m (singularValues_bound _ q)),
       (t (singularValues_bound _ q)).trans (by linarith [le_max_left r l])⟩

lemma GenericFiberAt.finite (h : ∀x, GenericFiberAt σ p x) (d : IsCompact (σ p).support) :
   (CrossingPairs (σ p).support).Finite := by
 apply ((GenericFiberAt.defects h d).biUnion (fun x _ => ((h x).finite_fiber.prod
         (h x).finite_fiber).image (fun i => ((x, i.1), (x, i.2))))).subset
 rintro ⟨⟨x, a⟩, y, b⟩ ⟨m, n, e, t, w⟩
 cases e
 exact mem_iUnion₂.mpr ⟨x, fun c => w.ne (congrArg Prod.snd ((regularFiber_params c).2 m n t)),
     (a, b), ⟨m, n⟩, rfl⟩

open CrossingDiagram CrossingDiagram.Realization

def crossingSign(L : FramedCurve) (v : PointPair) : Bool :=
  crossingOrientation (L.conormal v.1) (L.conormal v.2)

def positiveBranch(L : FramedCurve) (v w : Space) : Bool := decide (vx (L.conormal v)*(w.1-v.1) > 0)

def PresentsCurve (D : CrossingDiagram) (L : FramedCurve) : Prop :=
 D.support = L.support ∧ (D.crossings : Set PointPair) = CrossingPairs L.support ∧ D.crossingSign =
   crossingSign L ∧ D.branchSide = positiveBranch L

lemma exists_curvePresentation (h : ∀x, GenericFiberAt σ p x) (d : IsCompact (σ p).support) :
   ∃D, PresentsCurve D (σ p) :=
   ⟨{support := _, compact := d, crossings := (GenericFiberAt.finite h d).toFinset, crossingSign := crossingSign (σ p), branchSide := positiveBranch (σ p)},
    rfl, Finite.coe_toFinset (s := CrossingPairs _) _, rfl, rfl⟩

lemma transverse_at_crossing (D : CrossingDiagram) (L : FramedCurve)
  (c : D.support = L.support)(t : (D.crossings : Set PointPair) = CrossingPairs L.support)
  (h : ∀x, L.GenericAt x)
  (v : Space) (m : v ∈ D.support)(n : v ∉ D.offCrossings) :
    vx (L.conormal v) ≠ 0 := by
 intro x
 have k := ((h _).fold _ (show v ∈ L.support from c ▸ m) x).2.2.2
 exact n ⟨m, fun s => by
    rw [t] at s
    rcases s with (⟨⟨⟨a,b⟩,l,r⟩,⟨mm,nn,g,p,y⟩,e⟩|⟨⟨⟨a,b⟩,l,r⟩,⟨mm,nn,g,p,y⟩,e⟩)
      <;>cases g<;>cases e
    all_goals exact y.ne (congrArg Prod.snd (k mm nn p))⟩

lemma locally_offCrossings {D : CrossingDiagram} (v : Space) :
   ∀ᶠy in 𝓝 v, y ≠ v→ y ∈ D.support→ y ∈ D.offCrossings := by
 exact (((((D.crossings.finite_toSet.image Prod.fst).union
         (D.crossings.finite_toSet.image Prod.snd)).sdiff
        (t:={v})).isClosed.isOpen_compl.eventually_mem) (by simp)).mono fun _ m p h=>
          ⟨h, fun t => m ⟨t, p⟩⟩

lemma slope_strict {F : ℝ→ℝ} {w m : ℝ}
    (h : HasDerivAt F m w) (u : m ≠ 0) : ∀ᶠv in 𝓝 w, v ≠ w → 0 < (F v-F w)*m*(v-w) := by
 have t := h.tendsto_slope
 suffices i : ∀ᶠv in 𝓝[≠] w, v ≠ w→0 < (F v-F w)*m*(v-w) from
      by
       rw[eventually_nhdsWithin_iff] at i; exact i.mono fun _ k m => k m m

 filter_upwards [(t.mul_const m).eventually (lt_mem_nhds (mul_self_pos.mpr u))] with x y z
 have := mul_pos y (sq_pos_of_ne_zero (sub_ne_zero.mpr z))
 rw [slope_def_field] at this
 have h := sub_ne_zero.mpr z;convert this using 1; field_simp
/-- a puncture v has X-direction, giving two one-sided neighborhoods. -/
lemma branch_direction {D : CrossingDiagram} (u : PresentsCurve D (σ p))
    (H : ∀x, GenericFiberAt σ p x)
 {v : Space}(n : v ∈ D.support)(t : v ∉ D.offCrossings)(w : Bool)
 {x : Space→ℝ} (z : DifferentiableAt ℝ x v) {b : ℝ}
 (i : 0 < b*(fderiv ℝ x v (tangent ((σ p).conormal v)))) :
   (D.branchFilter v w).NeBot ∧
   (if w = decide (0 < b) then ∀ᶠy in D.branchFilter v w, x v < x y else ∀ᶠy in D.branchFilter v w,
       x y < x v) := by
  have l := transverse_at_crossing D _ u.1 u.2.1 (fun x => (H x).generic) v n t
  have e := H v.1
  have k : v ∈ (σ p).support := u.1 ▸ n
  obtain ⟨f, s, r, d⟩ := e.locallyImplicit v.2 k
  have g : LocalCoordinate σ p v cx f :=
    ⟨k, s.self_of_nhds.of_le (by simp),
      (by unfold IsCOneAt cx;fun_prop),r,d,fiberDeriv_x .. |>.trans_ne l⟩
  obtain ⟨g', m⟩ := g.exists_chart rfl

  let a := v.1
  let G : ℝ→Space := fun j => g' (p, j)
  have L : G a = v := m.root
  have h : ∀ᶠj in 𝓝 a, G j ∈ D.support ∧ (G j).1 = j :=
     by
     rw[u.1]
     exact (continuousAt_const.prodMk continuousAt_id).tendsto.eventually
       (m.mem_curve.and m.right_inv)

  have y := hasFiberDeriv (m.chart_cOne.differentiableAt one_ne_zero)
  have ne : ∃ᶠq in 𝓝[≠] a, decide (0 < vx ((σ p).conormal v)*(q-a)) = w := by
    have left : ∃ᶠq in 𝓝[≠] a, q < a :=
      ((eventually_mem_set.mpr (self_mem_nhdsWithin (a := a) (s := Iio a))).frequently.filter_mono (nhdsWithin_mono _ (fun _ i => i.ne)))
    have right : ∃ᶠq in 𝓝[≠] a, a < q :=
      ((eventually_mem_set.mpr (self_mem_nhdsWithin (a := a) (s := Ioi a))).frequently.filter_mono
          (nhdsWithin_mono _ (fun _ i => i.ne')))
    rcases lt_or_gt_of_ne l with lt|lt <;> cases w
    · exact right.mono fun q y=>by simp [(mul_neg_of_neg_of_pos lt (sub_pos.mpr y)).not_gt]
    · exact left.mono fun q y=>by simp [mul_pos_of_neg_of_neg lt (sub_neg.mpr y)]
    · exact left.mono fun q y=>by simp [(mul_neg_of_pos_of_neg lt (sub_neg.mpr y)).not_gt]
    exact right.mono fun q y=>by simp [mul_pos lt (sub_pos.mpr y)]
  have it : Tendsto G (𝓝[≠] a) (𝓝 v) :=
    tendsto_nhdsWithin_of_tendsto_nhds (L ▸ y.continuousAt.tendsto)
  have n₁ := ne.and_eventually
     (((show ∀ᶠj in 𝓝[≠] a, j ≠ a from self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds h)).and (it.eventually (locally_offCrossings (D := D) _)))
  constructor
  · rw [branchFilter, ←mem_closure_iff_nhdsWithin_neBot]

    exact mem_closure_iff_frequently.mpr
      (it.frequently (n₁.mono fun q i =>
        ⟨(i.2.2 (fun h => i.2.1.1 (i.2.1.2.2.symm.trans (congrArg Prod.fst h))) i.2.1.2.1),
          by simp only [u.2.2.2,positiveBranch,i.2.1.2.2]; exact i.1⟩))

  have z' : HasDerivAt (x∘G) _ a :=
       (((show HasFDerivAt x (fderiv ℝ x v) (G a) by rw[L];exact z.hasFDerivAt).comp a y).hasDerivAt)
  have d : vx ((σ p).conormal v) • fiberDeriv g' (p, a) 1 = tangent ((σ p).conormal v) := by
     have d := m.derivative.self_of_nhds;rw[m.root, fiberDeriv_x]at d; exact d
  rw[←d, map_smul, smul_eq_mul] at i
  let R := vx ((σ p).conormal v)
  let N := fderiv ℝ x v (fiberDeriv g' (p, a) 1)
  change 0 < b*(R*N) at i

  have nn:N≠0:=fun h=>by simp [h]at i
  have q : ∀ᶠz in D.branchFilter v w, (x v < x z ↔ w = decide (0 < b)) ∧ x v ≠ x z := by
     have d := slope_strict z' nn
     filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually m.left_inv),
        mem_nhdsWithin_of_mem_nhds ((continuousAt_fst (p := v)).eventually d)]
       with z x' y d
     have s : G z.1 = z := y (u.1 ▸ x'.1.1)
     have h := d (fun y => t ((L.symm.trans ((congrArg G y).symm.trans s)).symm ▸ x'.1))
     change 0 < (x (G z.1)-x (G a))*N*(z.1-v.1) at h
     rw [s, L]at h
     rw[←x'.2, u.2.2.2, positiveBranch]
     have j : R ≠ 0 := l

     have hh : 0 < (x z - x v)*(R*(z.1-v.1)*b) := by
        refine pos_of_mul_pos_left ?_ (sq_nonneg N)
        convert mul_pos h i using 1;ring

     change (_ ↔ decide (R*(z.1-v.1) > 0) = _) ∧ _
     rcases mul_pos_iff.mp hh with hh|hh
     · rcases mul_pos_iff.mp hh.2 with d|d
       all_goals simp only [show x v < x z from sub_pos.mp hh.1, gt_iff_lt]
       all_goals grind
     rcases mul_neg_iff.mp hh.2 with d|d
     all_goals simp only [(sub_neg.mp hh.1).not_gt, gt_iff_lt]
     all_goals grind
  split
  · exact q.mono fun _ y => y.1.mpr ‹_›
  exact q.mono fun _ y => lt_of_le_of_ne (le_of_not_gt (mt y.1.mp ‹_›)) y.2.symm

lemma calibrate {D : CrossingDiagram} (u : PresentsCurve D (σ p))
 (H : ∀x, GenericFiberAt σ p x)
 (E : D.Realization)
 (L : FramedCurve) (s : E.curve = L.curve)
 (q : ∀j ∈ D.crossings, D.crossingSign j = crossingOrientation (L.conormal (E.toCurve j.1))
     (L.conormal (E.toCurve j.2)))
 (p : ∀v ∈ D.support, v ∉ D.offCrossings→ DifferentiableAt ℝ (fun y => (E.toCurve y).1) v ∧
     0 < vx (L.conormal (E.toCurve v)) * fderiv ℝ (fun y => (E.toCurve y).1) v
       (tangent ((σ p).conormal v))) :
 CompatibleFraming D E L := ⟨s, fun n t w => branch_direction u H n t w (p _ n t|>.1)
     (p _ n t|>.2), q⟩

open DiagramIsotopy

def identityRealization {D : CrossingDiagram} (L : FramedCurve) (h : PresentsCurve D L) :
    D.Realization where
  toCurve := id
  curve := L.curve
  fromCurve := id
  continuousOn_toCurve := continuousOn_id
  continuousOn_fromCurve := continuousOn_id
  mapsTo_curve {v} := Eq.mp (congrArg (v ∈ ·) h.1)
  mapsTo_support {v} := Eq.mp (congrArg (v ∈ ·) h.1.symm)
  invOn := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  crossing_iff:= by intro v w; rw [←Finset.mem_coe,h.1,h.2.1];exact Iff.rfl

lemma generic_identityRealization {D : CrossingDiagram} (u : PresentsCurve D (σ p))
    (H : ∀x, GenericFiberAt σ p x) :
  GenericFraming D (identityRealization _ u) (σ p) :=
  ⟨fun x => (H x).generic,
    calibrate u H _ _ rfl (u.2.2.1 ▸ fun _ _ => rfl)
      (fun x v n =>
        let a : Space →L[ℝ] ℝ := .fst _ _ _
        let z : HasFDerivAt (fun y => ((identityRealization _ u).toCurve y).1) a x := a.hasFDerivAt
        ⟨z.differentiableAt, by
         rw[z.fderiv];exact mul_self_pos.mpr (transverse_at_crossing D _ u.1 u.2.1 (fun x => (H x).generic) _ v n)⟩)⟩

end

end OAI.Geometry.Skein.Projection
