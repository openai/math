import OAI.Geometry.Skein.Projection.RelativePerturbation

/-!
A small push in a positive normal direction defines the framing number through the colored degree.
It is invariant along framed movies and additive under horizontal separation.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open ContinuousMap

variable {L M N : FramedCurve} {a : ℝ} {g f : Space→Bool}

structure HorizontalSplit (a : ℝ) (L M N : FramedCurve) : Prop where
 avoids_cut : ∀x ∈ N.support, x.1 ≠ a
 left_lt (x)(h : x ∈ L.support) : x.1 < a
 right_gt (x)(h : x ∈ M.support) : a < x.1
 left_eq(x)(h : x ≤ a) : L.AgreeOnFiber N x
 right_eq(x)(h : a ≤ x) : M.AgreeOnFiber N x

namespace HorizontalSplit

lemma support_left_subset(h : HorizontalSplit a L M N) : L.support ⊆ N.support :=
    fun v m => show v.2 ∈ N.fiber v.1 from (h.left_eq _ (h.left_lt v m).le).sees ▸
      (show v.2 ∈ L.fiber _ from m)

lemma support_right_subset(h : HorizontalSplit a L M N) : M.support ⊆ N.support :=
    fun v m => show v.2 ∈ N.fiber v.1 from (h.right_eq _ (h.right_gt v m).le).sees ▸
      (show v.2 ∈ M.fiber _ from m)

lemma coloredDegree_split {z : ℤ}
    (t : HorizontalSplit a L M N) (s : HasColoredDegree N f z)
    (v : ContinuousOn f N.support) : ∃p q, z = p+q ∧ HasColoredDegree L f p ∧
      HasColoredDegree M f q := by
 obtain ⟨l, r, u, n⟩ := s
 obtain ⟨k, j, d, h⟩ := ClosedTiling.enlarge (l := min a l) (r := max a r)
 have z : N.curve.fiber a=∅:=eq_empty_of_forall_notMem fun y b => t.avoids_cut (a, y) b rfl
 have b := sorted_empty z (p := fun _ => 0)
 obtain ⟨_, i, p, w⟩ := n.grow u (d.trans_le (min_le_right ..)) (lt_of_le_of_lt (le_max_right ..) h)
 have q := v.mono (show N.curve.band k j ⊆ N.support from inter_subset_left)
 obtain ⟨D, x, y, _, _, m, o, _, _⟩ := p.1.split q
    (d.trans_le (min_le_left ..)) (lt_of_le_of_lt (le_max_left ..) h) ⟨_, _, b⟩
 cases m.ends.2.2.choose_spec.boundary_eq b
 obtain ⟨i, c⟩ :=
   m.exists_coloredReading (v.mono (show N.curve.band k a ⊆ N.support from inter_subset_left))
 obtain ⟨e, g⟩ :=
   o.exists_coloredReading (v.mono (show N.curve.band a j ⊆ N.support from inter_subset_left))
 exact ⟨_, _, hasStripDegree.single ⟨_, _, p, w⟩ (hasStripDegree.plus (a := a) ⟨_, _, c, rfl⟩
       ⟨_, _, g, rfl⟩) v,
     ⟨_, _, fun y l => ⟨(d.trans_le (min_le_right ..)).trans (u _ (t.support_left_subset l)).1, t.left_lt y l⟩,
        _, _, OrientedCurve.coloredReading_congr c (fun _ e => (t.left_eq _ e.2).symm.view), rfl⟩,
      _, _, fun y l => ⟨t.right_gt y l, (u _ (t.support_right_subset l)).2.trans (lt_of_le_of_lt (le_max_right ..) h)⟩,
        _, _, OrientedCurve.coloredReading_congr g (fun _ e => (t.right_eq _ e.1).symm.view), rfl⟩

lemma generic_parts (h : N.generic) (s : HorizontalSplit a L M N) : L.generic ∧ M.generic := by
 constructor
 · intro x; by_cases u : x < a
   · exact FramedCurve.generic_of_agreement (h _) ((show ∀ᶠ y in 𝓝 x, y <
           a from Iio_mem_nhds u).mono fun _ j => (s.left_eq _ (le_of_lt j)).symm)
   have l(y)(i : y ∈ L.fiber x) : False := u (s.left_lt (x, y) i)
   exact ⟨fun _ i _ => (l _ i).elim, fun _ _ i => (l _ i).elim⟩
 intro x; by_cases u : a < x
 · exact FramedCurve.generic_of_agreement (h _) ((show ∀ᶠ y in 𝓝 x, a < y from Ioi_mem_nhds u).mono
       fun _ j => (s.right_eq _ (le_of_lt j)).symm)
 have l(y)(i : y ∈ M.fiber x) : False := u (s.right_gt (x, y) i)
 exact ⟨fun _ i _ => (l _ i).elim, fun _ _ i => (l _ i).elim⟩

lemma pullback (p : HorizontalSplit a L M N) (q : Space→Space)
  (s : ∀x, (q x).1 < a ↔ x.1 < a) (u : ∀x, a < (q x).1 ↔ a < x.1) :
    HorizontalSplit a (L.pullback q) (M.pullback q) (N.pullback q) := by
 have go {x}{V : FramedCurve}
     (b : ∀z : TransversePlane, V.AgreeOnFiber N (q (x, z)).1) :
    (V.pullback q).AgreeOnFiber (N.pullback q) x := by
     exact ⟨Set.ext fun z => show (q (x, z)).2 ∈ V.fiber _ ↔ (q (x, z)).2 ∈ N.fiber (q (x, z)).1
        from by rw[(b z).sees],
       fun z i => congrArg (fun l => ContinuousLinearMap.comp (R₂ := ℝ) l (fderiv ℝ q (x, z))) ((b z).fr _ i)⟩
 refine ⟨?_, fun x i => (s _).mp (p.left_lt _ i), fun x i => (u _).mp (p.right_gt _ i), ?_, ?_⟩
 · intro x i h
   exact (lt_or_gt_of_ne (p.avoids_cut (q x) i)).elim (fun j => by have := (s _).mp j;simp [h] at this) (fun j => by have := (u _).mp j;simp [h] at this)
 · exact fun x j => go fun z => p.left_eq _ (le_of_not_gt (fun y => not_lt.mpr j ((u _).mp y)))
 exact fun x j => go fun z => p.right_eq _ (le_of_not_gt (fun y => not_lt.mpr j ((s _).mp y)))

lemma additive(t : HorizontalSplit a L M N) (p : L.regular) (w : M.regular) (u : N.regular)
    (z : ContinuousOn f N.support) : coloredDegree N f = coloredDegree L f+coloredDegree M f := by
 obtain ⟨r,d,e⟩:=find_genericizingIsotopy u {x:Space|x.1≠a} (isOpen_ne_fun continuous_fst continuous_const) t.avoids_cut

 have v (x : Space) : ((r 1 x).1 < a ↔ x.1 < a) ∧ (a < (r 1 x).1 ↔ a < x.1) := by
    let b := fun y => (r y x).1
    have c : Continuous b :=
      (d.diffeomorphismFamily.smooth.continuous.comp (continuous_id.prodMk continuous_const)).fst
    have h(y) : b y = a ↔ x.1 = a := by
       refine ⟨fun j => ?_, fun j => (congrArg Prod.fst (e _ _ fun k => k j)).trans j⟩
       exact ((congrArg Prod.fst ((d.diffeomorphismFamily.invertible y).bijective.1
               (e y (r y x) fun k => k j)))).symm.trans j
    have j:b 0=x.1:=by simp [b,d.start_id]
    rcases lt_trichotomy x.1 a with l|g|s
    · have : b 1 < a := lt_of_not_ge fun n => by
        obtain ⟨_, _, y⟩ := intermediate_value_Icc zero_le_one c.continuousOn
              ⟨j.trans_le l.le, n⟩
        exact l.ne ((h _).mp y)
      exact ⟨iff_of_true this l, iff_of_false this.not_gt l.not_gt⟩
    · change (b 1 < a ↔ _) ∧ (a < b 1 ↔ _); rw[(h 1).mpr g, g];exact ⟨.rfl, .rfl⟩

    · have : a < b 1 := lt_of_not_ge fun n => by
         obtain ⟨_, _, y⟩ := intermediate_value_Icc' zero_le_one c.continuousOn
              ⟨n, s.le.trans j.ge⟩
         exact s.ne ((h _).mp y).symm
      exact ⟨iff_of_false this.not_gt s.not_gt, iff_of_true this s⟩
 have x := t.pullback _ (fun _ => (v _).1) (fun _ => (v _).2)
 obtain ⟨b, c, j, g, k⟩ := x.coloredDegree_split (coloredDegree_spec u z r d)
    (z.comp (d.diffeomorphismFamily.invertible _).smooth.continuous.continuousOn (mapsTo_preimage _ _))
 obtain ⟨m, n⟩ := x.generic_parts d.generic_end
 exact j.trans (congrArg₂ (·+·)
   (IsInvariantDegree.single p (z.mono t.support_left_subset)
     (invariantDegree_of_generic ⟨d.diffeomorphismFamily, d.start_id, m⟩ p (z.mono t.support_left_subset) g) (coloredDegree_spec p (z.mono t.support_left_subset)))
   (IsInvariantDegree.single w (z.mono t.support_right_subset)
     (invariantDegree_of_generic ⟨d.diffeomorphismFamily, d.start_id, n⟩ w (z.mono t.support_right_subset) k) (coloredDegree_spec w (z.mono t.support_right_subset))))

end HorizontalSplit

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

def curveUnion(L M : FramedCurve) : FramedCurve := ⟨L.support∪M.support, L.conormal+M.conormal⟩

def indicatorColor{α : Type} (u : Set α) (x : α) : Bool := decide (x ∈ u)

def linkingDegree(L M : FramedCurve) := coloredDegree (curveUnion L M) (indicatorColor M.support)

variable {L M N : FramedCurve} {c : ℝ}

structure DisjointRegularLinks (L M : FramedCurve) : Prop where
 left_zeroOffSupport : L.ZeroOffSupport
 right_zeroOffSupport : M.ZeroOffSupport
 left_regular : L.regular
 right_regular : M.regular
 disjoint : Disjoint L.support M.support

theorem DisjointRegularLinks.reg (h : DisjointRegularLinks L M) : (curveUnion L M).regular := by
   refine ⟨h.left_regular.1.union h.right_regular.1, fun x => ?_⟩
   by_cases m : x ∉ M.support
   · refine (h.left_regular.2 _).like ?_
     exact (isOpen_compl_iff.mpr h.right_regular.1.isClosed |>.preimage (X := ℝ ×
           Space) continuous_snd).eventually_mem m |>.mono fun y i =>
       ⟨(or_iff_left i).symm, fun _ => (show _ = L.conormal y.2+M.conormal y.2 by rw[h.right_zeroOffSupport _ i, add_zero];rfl)⟩
   refine (h.right_regular.2 _).like ?_
   exact (isOpen_compl_iff.mpr h.left_regular.1.isClosed |>.preimage (X := ℝ ×
         Space) continuous_snd).eventually_mem
       (disjoint_right.mp h.disjoint (not_not.mp m)) |>.mono fun y i =>
       ⟨(or_iff_right i).symm, fun _ => (show _ = L.conormal y.2+M.conormal y.2 by rw[h.left_zeroOffSupport _ i, zero_add];rfl)⟩

lemma continuousOn_indicatorColor {α : Type}[TopologicalSpace α] {s t : Set α}
    (p : IsClosed s)(q : IsClosed t)(d : Disjoint s t) :
    ContinuousOn (indicatorColor t) (s∪t) :=
   (continuousOn_const (c := false)).congr
      (show EqOn (indicatorColor t) _ s from fun _ h => decide_eq_false (disjoint_left.mp d h))
      |>.union_of_isClosed ((continuousOn_const (c := true)).congr fun _ h => decide_eq_true h) p q

lemma DisjointRegularLinks.cont(h : DisjointRegularLinks L M) :
    ContinuousOn (indicatorColor M.support) (curveUnion L M).support :=
   continuousOn_indicatorColor h.left_regular.1.isClosed h.right_regular.1.isClosed h.disjoint

lemma DisjointRegularLinks.even(h : DisjointRegularLinks L M) : 2∣ linkingDegree L M :=
  (coloredDegree_spec h.reg h.cont).even h.reg

lemma slice_union (W Z : FramedSurface) (s : ℝ) :
   (W.join Z).slice s = curveUnion (W.slice s) (Z.slice s) := by
   refine congrArg (FramedCurve.mk _) (funext fun v => ?_); exact ContinuousLinearMap.ext (fun _ => rfl)

lemma linkingDegree_invariant {W Z : FramedSurface} {a b : ℝ} (z : W.ZeroOffSupport)
    (p : Z.ZeroOffSupport) (h : regularOnSlab W a b) (k : regularOnSlab Z a b)
   (s : a < b)
   (d : ∀y ∈ W.slab a b, y ∉ Z.support)
   (x : DisjointRegularLinks (W.slice a) (Z.slice a))(y : DisjointRegularLinks (W.slice b)
       (Z.slice b)) :
   linkingDegree (W.slice a) (Z.slice a) = linkingDegree (W.slice b) (Z.slice b) := by
   rw [linkingDegree, linkingDegree, ←slice_union, ←slice_union]
   have n : regularOnSlab (W.join Z) a b := fun t i =>
       (h t i).disjoint_union (k t i) (Eventually.of_forall fun _ => ⟨z, p⟩)
        (disjoint_left.mpr fun v w => d (t, v) ⟨i, w⟩)
   refine n.equal s (by rw[slice_union]; exact x.reg) (by rw[slice_union]; exact y.reg)
      (indicatorColor Z.support) ?_ (fun _ _ => rfl) (fun _ _ => rfl)
   rw [show (W.join Z).slab a b = W.slab a b ∪ Z.slab a b from Set.ext fun t => and_or_left]
   refine (continuousOn_indicatorColor (RegularSlab.compact_slab h).compact.isClosed
       (RegularSlab.compact_slab k).compact.isClosed
      (disjoint_left.mpr fun _ i j => d _ i j.2)).congr fun t m => ?_
   exact congrArg (fun j : Prop => decide j) (propext (and_iff_right (a := t.1 ∈ Icc a b)
         (m.elim And.left And.left))).symm

theorem linkingDegree_add {L' M' N' : FramedCurve}
    (d : HorizontalSplit c L M N) (p : HorizontalSplit c L' M' N')
    (i : DisjointRegularLinks L L')(j : DisjointRegularLinks M M') (k : DisjointRegularLinks N N') :
   linkingDegree N N' = linkingDegree L L'+linkingDegree M M' := by

   have g{A B C D : FramedCurve}{a : ℝ} (h : A.AgreeOnFiber C a)(p : B.AgreeOnFiber D a)
       (x : A.ZeroOffSupport)(y : C.ZeroOffSupport)
       (z : B.ZeroOffSupport)(v : D.ZeroOffSupport) :
       (curveUnion A B).AgreeOnFiber (curveUnion C D) a := by

     refine ⟨(show _ = C.fiber a ∪ D.fiber a from congrArg₂ Union.union h.sees p.sees), ?_⟩
     intro b s
     have n : A.conormal (a, b) = C.conormal (a, b) := by
        by_cases u : b ∈ A.fiber a
        · exact h.fr _ u
        exact (x _ u).trans (y _ (show b ∉ C.fiber a from h.sees ▸ u)).symm
     have l : B.conormal (a, b) = D.conormal (a, b) := by
        by_cases u : b ∈ B.fiber a
        · exact p.fr _ u
        exact (z _ u).trans (v _ (show b ∉ D.fiber a from p.sees ▸ u)).symm
     exact congrArg₂ (·+·) n l

   have y : HorizontalSplit c (curveUnion L L') (curveUnion M M') (curveUnion N N') := ⟨by
      rintro t (e|e);exact d.avoids_cut _ e;exact p.avoids_cut _ e,
      by rintro x (h|h);exact d.left_lt _ h;exact p.left_lt _ h,
      by rintro x (h|h);exact d.right_gt _ h;exact p.right_gt _ h,
      fun x v => g (d.left_eq x v) (p.left_eq x v) i.left_zeroOffSupport k.left_zeroOffSupport i.right_zeroOffSupport k.right_zeroOffSupport,
      fun x v => g (d.right_eq x v) (p.right_eq x v) j.left_zeroOffSupport k.left_zeroOffSupport j.right_zeroOffSupport k.right_zeroOffSupport⟩

   refine (y.additive i.reg j.reg k.reg k.cont).trans (congrArg₂ (·+·)
      (coloredDegree.same i.reg i.cont ?_).symm (coloredDegree.same j.reg j.cont ?_).symm)
   · exact fun x v => congrArg (fun p => decide p)
         (congrArg (fun A => x.2 ∈ A) (p.left_eq _ (y.left_lt x v).le).sees)
   exact fun x v => congrArg (fun p => decide p)
         (congrArg (fun A => x.2 ∈ A) (p.right_eq _ (y.right_gt x v).le).sees)

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace PushOff
open Function

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K U : Set E}

def firstNormalComponent(F : E→E→L[ℝ]TransversePlane) (d : E→E) (x : E) : ℝ := (F x (d x)).1

def PositiveNormal(F : E→E→L[ℝ]TransversePlane) (d : E→E) (K : Set E) :=
  ∀x ∈ K, 0 < firstNormalComponent F d x

structure CompactSmoothField(d : E→E) : Prop where
 smooth : ContDiff ℝ ∞ d
 compactSupport : ∃L, IsCompact L ∧ ∀x ∉ L, d x = 0

omit [FiniteDimensional ℝ E] in
lemma CompactSmoothField.zero : CompactSmoothField (0 : E→E) :=
  ⟨contDiff_const,∅, isCompact_empty, fun _ _ => rfl⟩

theorem exists_positive_extension (s : IsCompact K) (o : IsOpen U)
    (L : E→E→L[ℝ]TransversePlane)(h : ContinuousOn L K)(u : ∀x ∈ K, Surjective (L x))
    (d₀ : E→E) (i : CompactSmoothField d₀)
    (z : PositiveNormal L d₀ (K\U)) :
   ∃d, CompactSmoothField d ∧ EqOn d d₀ Uᶜ ∧ PositiveNormal L d K := by

  let R := fun d T => CompactSmoothField d ∧ EqOn d d₀ Uᶜ ∧ PositiveNormal L d (K∩T)
  let up(T : Set E) := ∀d T', R d T'→∃D, R D (T∪T')
  have pt(x)(m : x ∈ K) : ∃T∈𝓝 x, up T := by

    have a :
        ∃e : E→E, ContDiff ℝ ∞ e ∧ ∀ᶠ y in 𝓝 x, (y ∈ K→0 < firstNormalComponent L e y) ∧
          (y ∉ U→e y = d₀ y) := by
       by_cases g : x ∈ U
       · obtain ⟨v, w⟩ := u x m (1, 0)
         exact ⟨fun _ => v, contDiff_const, (eventually_nhdsWithin_iff.mp (((h x m).clm_apply
            (continuousWithinAt_const (b := v))).fst.eventually
            (lt_mem_nhds (show 0<(L x v).1 by rw[w];exact zero_lt_one)))).and
              ((o.eventually_mem g).mono fun _ e j => (j e).elim)⟩
       exact ⟨d₀, i.smooth, (eventually_nhdsWithin_iff.mp (((h x m).clm_apply
            (i.smooth.continuous.continuousWithinAt)).fst.eventually
             (lt_mem_nhds (z x ⟨m, g⟩)))).and
                 (Eventually.of_forall fun _ _ => rfl)⟩
    obtain ⟨e, P, y⟩ := a
    obtain ⟨b, M, c, r, w, k, s, u⟩ := exists_cutoff (isCompact_singleton (x := x))
        (show {t|(t∈K→0<firstNormalComponent L e t)∧ (t∉U → e t=d₀ t)}∈𝓝ˢ {x} from by rwa[nhdsSet_singleton])
    refine ⟨{y|b y=1}, by rwa [nhdsSet_singleton] at w, fun d T' j=>?_⟩
    refine ⟨fun y => (1-b y) • d y + b y • e y, ⟨((contDiff_const.sub c).smul
        j.1.smooth).add (c.smul P),
        _, k.union j.1.compactSupport.choose_spec.1, fun y t => by
           rw[u y (fun h => t (.inl h)), j.1.compactSupport.choose_spec.2 y (fun h => t (.inr h))];simp⟩, ?_, fun y ⟨n, t⟩ => ?_⟩
    · intro z v;dsimp
      rw[j.2.1 v]
      by_cases h : z ∈ M
      · rw [(s h).2 v, ← add_smul, sub_add_cancel, one_smul]
      simp [u z h]
    rw [firstNormalComponent]
    simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    by_cases l : y ∈ M
    · have d' : 0 < (L y (e y)).1 := (s l).1 n
      rcases t with t|t
      · simpa [show b y = 1 from t]
      have g : 0 < (L y (d y)).1 := j.2.2 y ⟨n, t⟩
      rcases eq_or_lt_of_le (r y).2 with a|a
      · simpa[a]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr a) g)
         (mul_nonneg (r y).1 d'.le)
    rcases t with t|t
    · exact (one_ne_zero (((show b y = 1 from t).symm).trans (u y l))).elim
    rw[u y l];simp only [sub_zero, one_mul, zero_mul, add_zero];exact j.2.2 y ⟨n, t⟩

  choose f g h using pt
  obtain ⟨t, m⟩ := s.elim_nhds_subcover' f g
  let a : K→ Set E := fun x => f x.val x.prop
  have q(v : Finset K) : ∃d, R d (⋃x ∈ v, a x) := by
    induction v using Finset.induction_on with
    | empty=> exact ⟨d₀,i,fun _ _=>rfl,by simp [PositiveNormal]⟩
    | @insert w t _ e=>
       obtain ⟨_, j⟩ := e
       rw[Finset.set_biUnion_insert]
       exact h w.val w.prop _ _ j

  obtain ⟨_, u, j, c⟩ := q t
  exact ⟨_, u, j, fun _ h => c _ ⟨h, m h⟩⟩

variable {d : E→E}

def pushMap (d : E→E) (t : ℝ) (x : E) := x+t • d x

lemma CompactSmoothField.shift (h : CompactSmoothField d) :
    ∀ᶠ t in 𝓝 (0 : ℝ), SmoothInvertible (pushMap d t) :=
 SmoothInvertible.supported (F := fun y => y.1 • d y.2)
  (contDiff_fst.smul (h.smooth.comp contDiff_snd)) (fun _ => zero_smul ..)
   h.compactSupport.choose_spec.1 (fun _ _ e => by simp[h.compactSupport.choose_spec.2 _ e])

variable {F : FramedLocus E}

omit [FiniteDimensional ℝ E] in
lemma local_disj {x : E} (v : FramedLocus.RegularAt (fun _ : ℝ => F) 0 x)
    (c : x ∈ F.support)(h : Continuous d)
    (z : 0 < firstNormalComponent F.conormal d x) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), x), 0 < p.1→p.2 ∈ F.support→pushMap d p.1 p.2 ∉ F.support := by
   obtain ⟨g, r, k, f⟩ := v.form c
   let H := fun x => g ((0 : ℝ), x)
   have w : SmoothNear H x :=
     (continuousAt_const.prodMk continuousAt_id).eventually r |>.mono fun _ i =>
       i.comp _ (contDiffAt_const.prodMk contDiffAt_id)

   have n : ContinuousAt (fderiv ℝ H) x := by

     exact w.self_of_nhds.continuousAt_fderiv (by simp)
   let B := fun p : ℝ×E => pushMap d p.1 p.2
   have i : Tendsto B (𝓝 ((0 : ℝ), x)) (𝓝 x) := by
      simpa [B, pushMap, Pi.add_def, Pi.add_apply] using
        ((continuous_snd.add (continuous_fst.smul (h.comp continuous_snd)) :
          Continuous B).continuousAt (x := (0, x))).tendsto

   have j :
       Tendsto (fun p : ℝ×E => fderiv ℝ H (B p) (d p.2)) (𝓝 (0, x)) (𝓝 (fderiv ℝ H x (d x))) := by
      have z : Continuous fun p : (E→L[ℝ]TransversePlane) × E => p.1 p.2 :=
        continuous_fst.clm_apply continuous_snd
      exact z.continuousAt.tendsto (x := (fderiv ℝ H x, d x)) |>.comp
         ((n.tendsto.comp i).prodMk_nhds (h.comp continuous_snd |>.continuousAt.tendsto))
   have m : 0 < (fderiv ℝ H x (d x)).1 :=
       have u : fderiv ℝ H x = F.conormal x := f.self_of_nhds c
        show 0<(fderiv ℝ H x (d x)).1 by rw [u]; exact z
   have e : ∀ᶠ p in 𝓝 ((0 : ℝ), x), (ContDiffAt ℝ ∞ H (B p) ∧
       0 < (fderiv ℝ H (B p) (d p.2)).1) ∧
       (B p ∈ F.support→H (B p) = 0) :=
      ((i.eventually w).and ((continuousAt_fst.tendsto.comp j).eventually (lt_mem_nhds m))).and
       ((tendsto_const_nhds (x := (0 : ℝ)) |>.prodMk_nhds i).eventually k|>.mono fun _ e => e.mp)

   obtain ⟨b, j, q⟩ := Metric.eventually_nhds_iff_ball.mp e
   filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), x) j] with p l a z y
   let I := Ioo (-b) b
   have u(t)(m : t ∈ I) : (t, p.2) ∈ Metric.ball ((0 : ℝ), x) b := by
      simp [Metric.mem_ball, Prod.dist_eq, abs_lt] at l ⊢
      exact ⟨m, l.2⟩
   let v(t) := (H (B (t, p.2))).1
   have n(t : ℝ)(m : t ∈ I) : HasDerivAt v (fderiv ℝ H (B (t, p.2)) (d p.2)).1 t := by
      have r := ((q _ (u _ m)).1.1.differentiableAt (by simp))
      have d' : HasDerivAt (fun y => B (y, p.2)) (d p.2) t := by
         simpa [B, pushMap, Pi.add_def] using
           ((hasDerivAt_const t p.2).add ((hasDerivAt_id' t).smul_const (d p.2)))
      exact hasFDerivAt_fst.comp_hasDerivAt t (r.hasFDerivAt.comp_hasDerivAt t d')
   have y₀ : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr j, j⟩
   have y₁ : p.1 ∈ I := (by simp [I, Metric.mem_ball, Prod.dist_eq, abs_lt] at l ⊢; exact l.1)
   have w := strictMonoOn_of_deriv_pos (convex_Ioo _ _) (f := v)
       (fun x h => (n x h).continuousAt.continuousWithinAt)
       (fun x h =>
         have t := interior_subset h
         (n x t).deriv.symm ▸ (q _ (u _ t)).1.2)
       y₀ y₁ a
   exact (w.ne (show _ by unfold v;rw[(q _ l).2 y, (q _ (u _ y₀)).2 (by simpa[B, pushMap])]))

omit [FiniteDimensional ℝ E] in
lemma conormal_regular
 {U : Set E}{L : E→E→L[ℝ]TransversePlane}{K : Set E}
 (p : ∀x ∈ K, FramedLocus.RegularAt (fun _ : ℝ => ⟨U, L⟩) 0 x)
 (s : K ⊆ U) :
 ContinuousOn L K ∧ ∀x ∈ K, Surjective (L x) := by
 refine ⟨fun x i => ?_, fun x i => (p x i).rank (s i)⟩
 obtain ⟨g, t, b, d⟩ := (p x i).form (s i)
 let H := fun x => g ((0 : ℝ), x)
 have h : ContinuousAt (fderiv ℝ H) x :=
   (t.self_of_nhds.comp x (contDiffAt_const.prodMk contDiffAt_id)).continuousAt_fderiv (by simp)
 have r : ∀ᶠ y in 𝓝 x, y ∈ K→L y = fderiv ℝ H y :=
     ((continuousAt_const.prodMk continuousAt_id).eventually d).mono fun _ n p => (n (s p)).symm
 exact h.continuousWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr r)
   (r.self_of_nhds i)

omit [FiniteDimensional ℝ E] in
lemma separated
 {U : Set E}{L : E→E→L[ℝ]TransversePlane}
 (p : ∀x ∈ K, FramedLocus.RegularAt (fun _ : ℝ => ⟨U, L⟩) 0 x)
 (s : IsCompact K)
 (n : K ⊆ U)
 (j : CompactSmoothField d)(r : PositiveNormal L d K) :
 ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀x ∈ K, pushMap d t x ∉ U :=
 ((UpperCompactAt.near_uniform (P := fun t x => 0 < t→x ∈ K→pushMap d t x ∉ U) s (fun x m =>
    ((local_disj (v := p x m) (c := n m) (h := j.smooth.continuous) (z := r _ m))).mono fun _ h s t => h s (n t))).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.and self_mem_nhdsWithin).mono fun _ h _x m => h.1 _ m h.2 m

end PushOff

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace PushOff
open Function

def NormalField(L : FramedCurve) (d : Space→Space) :=
  CompactSmoothField d ∧ PositiveNormal L.conormal d L.support

variable {L : FramedCurve} {d : Space→Space} {ε : ℝ}

lemma exists_normalField(u : L.regular) : ∃d, NormalField L d := by
 obtain ⟨h, j⟩ := conormal_regular (L := L.conormal) (fun _ _ => u.2 _) subset_rfl
 obtain ⟨_, s, _, p⟩ :=
   exists_positive_extension u.1 isOpen_univ _ h j 0 CompactSmoothField.zero
     (by simp[PositiveNormal])
 exact ⟨_, s, p⟩

def pushOffDegree (L : FramedCurve) (d : Space→Space) (ε : ℝ) :=
  linkingDegree L (L.pullback (pushMap d ε))

lemma regular_pullback {f : Space→Space} (u : L.regular) (v : SmoothInvertible f) :
    (L.pullback f).regular :=
 ⟨v.homeomorph.isCompact_preimage.mpr u.1,
    fun _ => (u.2 _).pullback (r := id) (l := fun _ : ℝ => f)
       (Eventually.of_forall fun _ => contDiffAt_id)
       (Eventually.of_forall fun _ => v.smooth.contDiffAt.comp _ contDiffAt_snd) (v.surjective_fderiv _)⟩

lemma eventually_disjointRegularLinks (u : L.regular) (b : L.ZeroOffSupport) (m : NormalField L d) :
 ∀ᶠ ε in 𝓝[>] (0 : ℝ),
   DisjointRegularLinks L (L.pullback (pushMap d ε)) := by
 filter_upwards [m.1.shift.filter_mono nhdsWithin_le_nhds,
    separated (U := L.support) (L := L.conormal) (fun _ _ => u.2 _) u.1 subset_rfl m.1 m.2] with ε v q
 exact ⟨b, b.etch _, u, regular_pullback u v, disjoint_left.mpr fun _ e => q _ e⟩

lemma zeroOffSupport_pullback (L : FramedCurve) (k : L.ZeroOffSupport) (f) :
    (pullbackMovie L f).ZeroOffSupport :=
 fun _ h=>show _ ∘L _=0 from by rw [k _ h];rfl

def RegularFramedLink (L : FramedCurve) := L.regular ∧ L.ZeroOffSupport

lemma RegularFramedLink.alike (h : RegularFramedLink L) : (constantMovie L).ZeroOffSupport :=
  zeroOffSupport_pullback L h.2 _

lemma normalField_stable (u : RegularFramedLink L) (m : NormalField L d) :
   ∃z, ∀ᶠ ε in 𝓝[>] (0 : ℝ), pushOffDegree L d ε = z := by
 obtain ⟨e, i, j⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((m.1.shift.filter_mono
        nhdsWithin_le_nhds).and (eventually_disjointRegularLinks u.1 u.2 m))
 let p := e/2
 have a : p ∈ Ioo 0 e := ⟨half_pos i, half_lt_self i⟩
 refine ⟨pushOffDegree L d p, ?_⟩
 filter_upwards [Ioo_mem_nhdsGT i] with y n
 have y₁ := j n
 let t := Real.smoothTransition
 let r := fun s => (1-t s)*y+t s*p
 have hr(s) : r s ∈ Ioo 0 e := convex_Ioo (𝕜 := ℝ) _ _
    n a (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg s)
    (sub_add_cancel _ _)
 let g := fun s => pushMap d (r s)
 have hc:ContDiff ℝ ∞ r:=by unfold r t; have d:=Real.smoothTransition.contDiff (n:=⊤);fun_prop
 have dc : DiffeomorphismFamily g := ⟨fun s => (j (hr s)).1,
   contDiff_snd.add ((hc.comp contDiff_fst).smul (m.1.smooth.comp contDiff_snd))⟩
 have sl(s) :
     DisjointRegularLinks ((constantMovie L).slice s) ((pullbackMovie L (uncurry g)).slice s) := by
    rw[slice_constantMovie, slice_pullbackMovie _ dc.smooth]; exact (j (hr s)).2
 have b := linkingDegree_invariant u.alike (zeroOffSupport_pullback L u.2 (uncurry g))
    (show regularOnSlab (constantMovie L) 0 1 from fun _ _ => regular_pullbackMovie u.1 DiffeomorphismFamily.id _)
    (fun _ _ => regular_pullbackMovie u.1 dc _)
    zero_lt_one (fun x a => disjoint_left.mp (sl x.1).disjoint (show x.2 ∈ ((constantMovie L).slice x.1).support from a.2))
    (sl 0) (sl 1)
 simpa [slice_constantMovie, slice_pullbackMovie _ dc.smooth, uncurry, g, r, t,
     pushOffDegree] using b

variable {a b : ℝ}

lemma interpolate_normal_fields {c e : Space→Space} (x : a < b) (h : CompactSmoothField c)
    (v : CompactSmoothField e) :
   ∃d : SpaceTime→SpaceTime, CompactSmoothField d ∧ (∀t, d (a, t) = (0, c t)) ∧
     (∀t, d (b, t) = (0, e t)) := by
 obtain ⟨j, D, hj, _, m, u, _, p⟩ := exists_cutoff isCompact_Icc (K := Icc a b) univ_mem
 let y := fun q => (b-q)/(b-a)
 let z : SpaceTime→SpaceTime :=
   fun q : SpaceTime => (0, j q.1 • (y q.1 • c q.2 + (1-y q.1) • e q.2))
 obtain ⟨K, w, t⟩ := h.2
 obtain ⟨R, l, s⟩ := v.2

 refine ⟨z, ⟨?_, _, u.prod (w.union l), ?_⟩, ?_, ?_⟩
 · unfold z y;have := h.smooth;have := v.smooth
   exact contDiff_const.prodMk ((hj.comp contDiff_fst).smul (by fun_prop))
 · intro x i
   rcases show x.1∉D ∨ x.2∉K∧x.2∉R from by exact (not_and_or.mp i).imp _root_.id (fun h=>⟨fun e=>h (Or.inl e),fun e=>h (Or.inr e)⟩) with
      n|⟨n,k⟩
   · simp [z, p _ n]
   simp [z, t _ n, s _ k]
 · intro q; simp [z, (eventually_nhdsSet_iff.mp m _ (left_mem_Icc.mpr x.le)).self_of_nhds, y, (sub_pos.mpr x).ne']
 intro q; simp [z, (eventually_nhdsSet_iff.mp m _ (right_mem_Icc.mpr x.le)).self_of_nhds, y]

variable {W : FramedSurface}

theorem pushOffDegree_eq
    (m : regularOnSlab W a b)(k : a < b)(z : W.ZeroOffSupport)
    (u : RegularFramedLink (W.slice a))(v : RegularFramedLink (W.slice b))
    {D E : Space→Space}(h : NormalField (W.slice a) D)(g : NormalField (W.slice b) E) :
   ∀ᶠ ε in 𝓝[>] (0 : ℝ), pushOffDegree (W.slice a) D ε = pushOffDegree (W.slice b) E ε := by
 have r(x)(j : x ∈ W.slab a b) : FramedLocus.RegularAt (fun _ : ℝ => framedLocus W) 0 x :=
   (m _ j.1).framedLocus _
 have s : W.slab a b ⊆ W.support := fun _ e => e.2
 obtain ⟨c, p⟩ := conormal_regular r s
 obtain ⟨d, q, a₀, b₀⟩ := interpolate_normal_fields k h.1 g.1
 have e : PositiveNormal W.conormal d (W.slab a b \ (Prod.fst ⁻¹' Ioo a b)) := by
   rintro ⟨x, y⟩ ⟨⟨t, j⟩, n⟩
   rcases le_iff_eq_or_lt.mp t.1 with rfl|i
   · unfold firstNormalComponent;rw[a₀];exact h.2 y j
   rcases le_iff_eq_or_lt.mp t.2 with rfl|l
   · unfold firstNormalComponent;rw[b₀];exact g.2 y j
   exact (n ⟨i, l⟩).elim
 obtain ⟨f, w, j, x⟩ :=
   exists_positive_extension (RegularSlab.compact_slab m).compact
     (isOpen_Ioo.preimage continuous_fst) _ c p d q e

 let t (y) := (W.pullback (pushMap f y))

 have cd : ContDiff ℝ ∞ (uncurry (pushMap f)) :=
   contDiff_snd.add (contDiff_fst.smul (w.smooth.comp contDiff_snd))
 have H : RegularSlab t 0 a b :=
   RegularSlab.shift m cd (by unfold pushMap;simpa using (SmoothInvertible.id : SmoothInvertible (@id SpaceTime)))
   (fun _ _ => by simp[pushMap]) ⟨_, w.compactSupport.choose_spec.1.image continuous_snd,
     Eventually.of_forall (fun ε y n => by
       simp [pushMap, w.compactSupport.choose_spec.2 _ fun i => n (mem_image_of_mem _ i)])⟩
 have ff : ∀ᶠ y in 𝓝 (0 : ℝ), regularOnSlab (t y) a b :=
    (UpperCompactAt.near_uniform (P := fun y u => RegularSlice t y u) isCompact_Icc
      (fun u i => (H u (show u ∈ Icc a b from i)).eventually_regularSlice)).mono fun w b s i =>
        RegularSlice.pull (r := fun _ : ℝ => w) (Eventually.of_forall fun _ => contDiffAt_const) (b s i)

 filter_upwards [ff.filter_mono nhdsWithin_le_nhds,
    separated r (RegularSlab.compact_slab m).compact s w x, eventually_disjointRegularLinks u.1 u.2 h, eventually_disjointRegularLinks v.1 v.2 g] with ε i n y b'
 -- Endpoints via f derivative relative slice times b.
 have d(y)(l : Space→Space)(p : ∀t, f (y, t) = (0, l t)) :
     (t ε).slice y = (W.slice y).pullback (pushMap l ε) := by
    have m : (fun t => pushMap f ε (y, t)) = (fun t => (y, pushMap l ε t)) := funext fun t => by
       unfold pushMap;rw [p t];ext <;> simp
    refine congr (congrArg FramedCurve.mk (Set.ext ?_)) (funext fun s => ?_)

    · intro s; exact show pushMap f ε (y,s) ∈ W.support ↔ _ from by rw [congrFun m s];rfl
    apply ContinuousLinearMap.ext; intro n
    change W.conormal (pushMap f ε (y, s)) (fderiv ℝ (pushMap f ε) (y, s) (0, n)) = _
    rw [congrFun m s, ← show fiberDeriv (pushMap f ε) (y, s) n = fderiv ℝ (pushMap f ε) (y, s)
        (0, n) from
          DFunLike.congr_fun (fiberDeriv_eq ((cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _)) _]
    have a := ((cd.comp (contDiff_const.prodMk
        (contDiff_const.prodMk contDiff_id))) : ContDiff ℝ ∞ (fun t => pushMap f ε (y, t)))
    unfold fiberDeriv
    change ContDiff ℝ ∞ (fun t => pushMap f ε (y, t)) at a
    rw [m] at a ⊢
    have hd : DifferentiableAt ℝ (pushMap l ε) s := a.snd.differentiable (by simp) s
    rw[((hasFDerivAt_const y s).prodMk hd.hasFDerivAt).fderiv]
    rfl
 have aq := d a D fun t => (j (show (a, t) ∉ _ from left_notMem_Ioo)).trans (a₀ t)
 have bq := d b E fun t => (j (show (b, t) ∉ _ from right_notMem_Ioo)).trans (b₀ t)

 rw [pushOffDegree, pushOffDegree, ← aq, ← bq]
 exact linkingDegree_invariant z (z.etch _) m i k n (aq.symm ▸ y) (bq.symm ▸ b')

end PushOff

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {L M N : FramedCurve} {a b : ℝ} {W : FramedSurface}

def PushOff.HasFramingNumber (L : FramedCurve) (k : ℤ) :=
  ∀d, NormalField L d → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    -pushOffDegree L d ε = 2*k

lemma PushOff.exists_framingNumber (h : RegularFramedLink L) : ∃k, HasFramingNumber L k := by
 obtain ⟨d, q⟩ := exists_normalField h.1
 obtain ⟨z, v⟩ := normalField_stable h q
 obtain ⟨ε, x, m⟩ := Eventually.exists (v.and (eventually_disjointRegularLinks h.1 h.2 q))
 subst z
 obtain ⟨k, i⟩ := m.even
 refine ⟨-k, fun e n => ?_⟩
 have s := pushOffDegree_eq (W := constantMovie L)
    (fun _ _ => regular_pullbackMovie h.1 DiffeomorphismFamily.id _) zero_lt_one h.alike
 have c : ∀ᶠ ε in 𝓝[>] (0 : ℝ), pushOffDegree L d ε = pushOffDegree L e ε := by
    simp only [slice_constantMovie] at s
    exact s h h q n
 exact (v.and c).mono fun t b => show -pushOffDegree L e t = 2 * -k from by
    rw [←b.2, b.1,
      show pushOffDegree L d ε = 2*k from i]
    ring

def FramedCurve.framingNumber (L : FramedCurve) := if h : PushOff.RegularFramedLink L then
    (PushOff.exists_framingNumber h).choose else 0

lemma PushOff.RegularFramedLink.framingNumber_spec(h : RegularFramedLink L) :
    HasFramingNumber L L.framingNumber := by
 rw [FramedCurve.framingNumber, dite_eq_left h]
 exact (exists_framingNumber h).choose_spec

theorem PushOff.framingNumber_invariant (h : regularOnSlab W a b) (k : a < b) (z : W.ZeroOffSupport)
    (u : RegularFramedLink (W.slice a))(v : RegularFramedLink (W.slice b)) :
  (W.slice a).framingNumber = (W.slice b).framingNumber := by
 obtain ⟨_, x⟩ := exists_normalField u.1
 obtain ⟨_, y⟩ := exists_normalField v.1
 obtain ⟨_, l, m, n⟩ :=
   Eventually.exists ((u.framingNumber_spec _ x).and ((v.framingNumber_spec _ y).and
         (pushOffDegree_eq h k z u v x y)))
 omega

lemma PushOff.preserves_sides {d : Space→Space} (f : CompactSmoothField d)
    (z : ∀x : Space, x.1 = a→d x = 0) :
  ∀ᶠ y in 𝓝[>] (0 : ℝ), (∀x, (pushMap d y x).1 < a ↔ x.1 < a) ∧
                             (∀x, a < (pushMap d y x).1 ↔ a < x.1) := by
 obtain ⟨b, i, q⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (f.shift.filter_mono nhdsWithin_le_nhds)
 filter_upwards [Ioo_mem_nhdsGT i] with y j
 suffices ∀x, ((pushMap d y x).1 < a ↔ x.1 < a) ∧
                             (a<(pushMap d y x).1 ↔ a<x.1) by exact ⟨fun x=>(this x).1,fun x=>(this x).2⟩
 intro x
 let k := fun t => (pushMap d t x).1
 have c : Continuous k :=
   (continuous_const.add (continuous_id.smul (continuous_const (y := d x)))).fst
 have h(t)(m : t ∈ Icc 0 y)(g : k t = a) : x.1 = a := by
    have l := z _ g
    exact ((congrArg Prod.fst ((q (show t ∈ Ico 0 b from ⟨m.1, m.2.trans_lt j.2⟩)).bijective.1
         (show pushMap d t (pushMap d t x) = pushMap d t x from by
            rw[pushMap, l, smul_zero, add_zero])))).symm.trans g

 have v:k 0=x.1:=by simp [k,pushMap]
 rcases lt_trichotomy x.1 a with l|g|s
 · have : k y < a := lt_of_not_ge fun n => by
       obtain ⟨_, m, p⟩ := intermediate_value_Icc j.1.le c.continuousOn
              ⟨v.trans_le l.le, n⟩
       exact l.ne (h _ m p)
   exact ⟨iff_of_true this l, iff_of_false this.not_gt l.not_gt⟩
 · simp [pushMap, z _ g, g]
 have : a < k y := lt_of_not_ge fun n => by
         obtain ⟨_, m, p⟩ := intermediate_value_Icc' j.1.le c.continuousOn
              ⟨n, s.le.trans v.ge⟩
         exact s.ne (h _ m p).symm
 exact ⟨iff_of_false this.not_gt s.not_gt, iff_of_true this s⟩

theorem PushOff.framingNumber_horizontalSplit (h : HorizontalSplit a L M N)
  (s : RegularFramedLink L) (t : RegularFramedLink M)(u : RegularFramedLink N) : N.framingNumber =
    L.framingNumber+M.framingNumber := by
 obtain ⟨g, k⟩ := conormal_regular (L := N.conormal) (fun _ _ => u.1.2 _) subset_rfl
 obtain ⟨d, p, y, b⟩ := exists_positive_extension u.1.1
   (isOpen_ne_fun (continuous_fst (Y := TransversePlane)) (continuous_const (y := a))) _ g k 0 PushOff.CompactSmoothField.zero
   (fun x i => (i.2 (h.avoids_cut _ i.1)).elim)
 have i : NormalField N d := ⟨p, b⟩
 have j : NormalField L d := ⟨p, fun x e => by
    rcases x with ⟨z, w⟩;unfold firstNormalComponent
    rw[(h.left_eq _ (h.left_lt _ e).le).fr _ e]; exact b _ (h.support_left_subset e)⟩
 have k : NormalField M d := ⟨p, fun x e => by
    rcases x with ⟨z, w⟩;unfold firstNormalComponent
    rw[(h.right_eq _ (h.right_gt _ e).le).fr _ e]; exact b _ (h.support_right_subset e)⟩
 obtain ⟨_, x, z, w, l, m, n, c, r⟩ :=
   Eventually.exists ((s.framingNumber_spec _ j).and ((t.framingNumber_spec _ k).and
   ((u.framingNumber_spec _ i).and ((eventually_disjointRegularLinks s.1 s.2 j).and ((eventually_disjointRegularLinks t.1 t.2 k).and
    ((eventually_disjointRegularLinks u.1 u.2 i).and (preserves_sides p (a := a) fun x v => y (fun e => e v))))))))
 have := linkingDegree_add h (h.pullback _ c r) l m n
 unfold pushOffDegree at *
 omega

end

end OAI.Geometry.Skein.Projection
