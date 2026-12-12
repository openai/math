import OAI.Geometry.Skein.Projection.ColoredDegree

/-!
Positive affine changes of time and deformations of the spatial coordinates preserve the movie
construction.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace FramedLocus

def AgreeAt (A B : FramedLocus E) (v : E) :=
   (v ∈ A.support ↔ v ∈ B.support) ∧ (v ∈ A.support → A.conormal v = B.conormal v)

variable {σ τ : J→ FramedLocus E} {p : J} {x : E}

theorem RegularAt.like (h : RegularAt σ p x) (i : ∀ᶠ z in 𝓝 (p, x), AgreeAt (σ z.1) (τ z.1) z.2) :
 RegularAt τ p x := by
 have a := i.self_of_nhds
 constructor
 · exact fun v => (i.and (h.away (mt a.1.mp v))).mono fun z m y => m.2 (m.1.1.mpr y)
 · intro v;rw [←a.2 (a.1.mpr v)]
   exact h.rank (a.1.mpr v)
 intro v
 obtain ⟨f, s, u, w⟩ := h.form (a.1.mpr v)
 exact ⟨f, s, (i.and u).mono fun _ m => m.1.1.symm.trans m.2,
   (i.and w).mono fun z m p => (m.2 (m.1.1.mpr p)).trans (m.1.2 (m.1.1.mpr p))⟩

end FramedLocus

namespace FramedSurface

def ZeroOffSupport (W : FramedSurface) := ∀p, p ∉ W.support→W.conormal p = 0

lemma ZeroOffSupport.etch {W : FramedSurface} (d : W.ZeroOffSupport) (f : SpaceTime→SpaceTime) :
    (W.pullback f).ZeroOffSupport :=
 fun v h=> by change _ ∘L _=0; rw [d _ h]; rfl

def join (W Z : FramedSurface) : FramedSurface := ⟨W.support∪Z.support, W.conormal+Z.conormal⟩

end FramedSurface

variable {W Z : FramedSurface} {σ τ : J→ FramedSurface} {p : J} {t : ℝ}

lemma RegularSlice.disjoint_union (h : RegularSlice σ p t) (r : RegularSlice τ p t)
    (z : ∀ᶠ q in 𝓝 p, (σ q).ZeroOffSupport ∧ (τ q).ZeroOffSupport)
    (o : Disjoint ((σ p).slice t).support ((τ p).slice t).support) :
    RegularSlice (fun q => (σ q).join (τ q)) p t := by
 obtain ⟨K, l, u⟩ := h.upperCompact.locally_compact_bound
 obtain ⟨L, m, b⟩ := r.upperCompact.locally_compact_bound
 refine RegularSlice.of_framedLocus (fun y => ?_)
     ⟨_, l.union m, (u.and b).mono fun _ j => union_subset_union j.1 j.2⟩
 rcases show y∉ ((σ p).slice t).support ∨ y∉ ((τ p).slice t).support from Classical.or_iff_not_imp_left.mpr fun m=>Set.disjoint_left.mp o (not_not.mp m) with e|e
 · refine (r.framedLocus y).like ?_
   filter_upwards [(h.framedLocus y).away e, continuousAt_fst.eventually z] with q n i
   exact ⟨(or_iff_right n).symm, fun _ => (show _ = (σ q.1).conormal q.2+_ by rw [i.1 _ n, zero_add];rfl)⟩
 refine (h.framedLocus y).like ?_
 filter_upwards [(r.framedLocus y).away e, continuousAt_fst.eventually z] with q n i
 exact ⟨(or_iff_left n).symm, fun _ => (show _ = _+(τ q.1).conormal q.2 by rw [i.2 _ n, add_zero];rfl)⟩

/-- Exact germ across time strip. -/
def AgreeAtTime (W Z : FramedSurface) (t : ℝ) : Prop :=
  ∀v, ((t, v) ∈ W.support ↔ (t, v) ∈ Z.support) ∧ W.conormal (t, v) = Z.conormal (t, v)

lemma AgreeAtTime.symm (h : AgreeAtTime W Z t) : AgreeAtTime Z W t :=
  fun v => ⟨(h _).1.symm, (h v).2.symm⟩

lemma AgreeAtTime.ends (h : AgreeAtTime W Z t) : W.slice t = Z.slice t := by
  unfold FramedSurface.slice
  exact congr (congrArg FramedCurve.mk (Set.ext fun x => (h x).1)) (funext fun _ => congrArg
      (ContinuousLinearMap.comp · _) ((h _).2))

lemma RegularSlice.congr (h : RegularSlice σ p t)
  (u : ∀ᶠ w in 𝓝 (p, t), AgreeAtTime (σ w.1) (τ w.1) w.2) : RegularSlice τ p t := by
 obtain ⟨K, k, s⟩ := h.upperCompact.locally_compact_bound
 refine RegularSlice.of_framedLocus (fun y => (h.framedLocus _).like ?_)
    ⟨_, k, (s.and u).mono fun _ m _ i => m.1 ((m.2 _).1.mpr i)⟩
 filter_upwards [(continuousAt_fst.prodMk continuousAt_snd.fst).eventually u] with q n
 exact ⟨(n _).1, fun _ => (n _).2⟩

variable {a b : ℝ}

def AgreeNearSlab (W Z : FramedSurface) (a b : ℝ) :=
  ∀t ∈ Icc a b, ∀ᶠ y in 𝓝 t, AgreeAtTime W Z y

lemma AgreeNearSlab.isotopic (h : AdmissibleMovie W a b) (v : AgreeNearSlab W Z a b) :
    (movieCondition a b).ConnectedBy W Z := by
 let g := fun k : ℝ => if k = 1 then Z else W
 refine ⟨g, fun p _ => ?_, by simp [g], by simp [g]⟩
 have s : RegularMovie (fun _ : ℝ => W) p a b := h.sits
 have q (t)(i : t ∈ Icc a b) : ∀ᶠ y in 𝓝 (p, t), AgreeAtTime W (g y.1) y.2 :=
   (continuousAt_snd.eventually (v _ i)).mono fun y d => by
     unfold g;split
     · exact d
     exact fun x => ⟨Iff.rfl, rfl⟩
 exact ⟨fun t i => (s.regularSlab _ i).congr (q t i), s.span,
     show FramedCurve.generic _ from by
        rw [←show W.slice a = (g p).slice a from (q _ (left_mem_Icc.mpr s.span.le)).self_of_nhds.ends];exact s.begin,
     show FramedCurve.generic _ from by
        rw [←show W.slice b = (g p).slice b from (q _ (right_mem_Icc.mpr s.span.le)).self_of_nhds.ends];exact s.end_⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace OrientedCurve
variable {S T : OrientedCurve} {l r c t : ℝ} {A B : OrientedBoundary}

structure AgreeOnFiber(S T : OrientedCurve) (t : ℝ) : Prop where
 points : S.fiber t = T.fiber t
 dirs : ∀z ∈ S.fiber t, S.direction (t, z) = T.direction (t, z)

lemma AgreeOnFiber.sort (h : AgreeOnFiber S T t) {p} (d : OrderedFiber S t A p) :
    OrderedFiber T t A p :=
 ⟨h.points ▸ d.range_eq_fiber, d.strictMono_y, fun i => (h.dirs _ (d.mem _)).symm.trans
     (d.directions i)⟩

def transportGraphs (u : StrandGraphs S l r A) (h : ∀x ∈ uIcc l r, AgreeOnFiber S T x) :
    StrandGraphs T l r A :=
 ⟨u.graph, u.ne, u.continuousOn, fun _ => (h _ right_mem_uIcc).points ▸ u.limit_mem _,
     fun x i v => (h x i).sort (u.sorted x i v)⟩

lemma elementaryStrip_congr {x : Word A B}
   (p : ElementaryStrip S l r x)(h : ∀y ∈ Icc l r, AgreeOnFiber S T y) :
     ElementaryStrip T l r x := by
 cases p with
 | regularStrip f=>exact .regularStrip ⟨transportGraphs f.toStrandGraphs ((uIcc_of_lt f.lt).symm ▸ h),f.lt,(h _ (right_mem_Icc.mpr f.lt.le)).sort f.sorted_right⟩
 | @box B c f s q=>
   have d : ∀z ∈ uIcc l c, AgreeOnFiber S T z :=
     uIcc_of_lt f.lower ▸ fun _ p => h _ (Icc_subset_Icc le_rfl f.upper.le p)
   have v : ∀z ∈ uIcc r c, AgreeOnFiber S T z := uIcc_comm r c ▸ uIcc_of_lt f.upper ▸
       fun _ p => h _ (Icc_subset_Icc f.lower.le le_rfl p)
   have e := h c ⟨f.lower.le, f.upper.le⟩
   have i:¬RegularFiber T c := by
     have y : AgreeOnFiber T S c := ⟨e.points.symm, fun _ z => (e.dirs _ (e.points ▸ z)).symm⟩
     rintro ⟨_, _, b⟩;exact f.singular ⟨_, _, y.sort b⟩
   refine .box ⟨f.lower, f.upper, transportGraphs f.left d, transportGraphs f.right v, i⟩ ?_
   cases s
   · exact ⟨e.points.symm.trans q.1, q.2, q.3, q.4⟩
   · exact ⟨e.points.symm.trans q.1, q.2, q.3, q.4⟩
   exact ⟨e.points.symm.trans q.1, q.2, q.3, q.4, q.5⟩

lemma fiberColors_eq (h : AgreeOnFiber S T t) {p} (e : OrderedFiber S t A p) (f : Space→Bool) :
    fiberColors S t A f = fiberColors T t A f := by
   funext i;unfold fiberColors;rw [e.orderedPoint_eq, (h.sort e).orderedPoint_eq]

lemma scan_congr {x : Word A B} {f s} (e : ReadsStates S f l r x s)
   (h : ∀y ∈ Icc l r, AgreeOnFiber S T y) :
   ReadsStates T f l r x s := by
  induction e with
  | box p i v w=>
   exact .box (elementaryStrip_congr p h) i
     (v.trans (fiberColors_eq (h _ (left_mem_Icc.mpr p.ends.1.le)) p.ends.2.1.choose_spec f))
     (w.trans (fiberColors_eq (h _ (right_mem_Icc.mpr p.ends.1.le)) p.ends.2.2.choose_spec f))
  | chain e g p q=>
   exact .chain
     (p fun _ d => h _ (Icc_subset_Icc le_rfl g.ends.1.le d))
     (q fun _ d => h _ (Icc_subset_Icc e.ends.1.le le_rfl d))

lemma coloredReading_congr {x : Word A B} {f i} (e : ColoredReading S f l r x i)
   (h : ∀y ∈ Icc l r, AgreeOnFiber S T y) : ColoredReading T f l r x i :=
  ⟨scan_congr e.1 h, e.2.trans
    (fiberColors_eq (h _ (left_mem_Icc.mpr e.1.ends.1.le)) e.1.ends.2.1.choose_spec f)⟩

end OrientedCurve

namespace FramedCurve
variable {L M : FramedCurve} {t : ℝ}

structure AgreeOnFiber (L M : FramedCurve) (t : ℝ) : Prop where
 sees : L.fiber t = M.fiber t
 fr : ∀v ∈ L.fiber t, L.conormal (t, v) = M.conormal (t, v)

lemma AgreeOnFiber.symm (h : AgreeOnFiber L M t) : AgreeOnFiber M L t :=
  ⟨h.sees.symm, fun _ j => (h.fr _ (h.sees ▸ j)).symm⟩

lemma AgreeOnFiber.view (h : AgreeOnFiber L M t) : L.curve.AgreeOnFiber M.curve t :=
 ⟨h.sees, fun _ e => congrArg signOption (congrArg vx (h.fr _ e))⟩

lemma generic_of_agreement (v : L.GenericAt t)
    (q : ∀ᶠ x in 𝓝 t, AgreeOnFiber L M x) : M.GenericAt t := by
  have e := q.self_of_nhds
  constructor
  · intro x i n
    obtain ⟨w, ⟨m, u, z, c⟩, a, b⟩ := v.fold _ (e.sees ▸ i) (by rw [(e.symm.fr _ i).symm];exact n)
    rw[e.symm.fr _ i]
    refine ⟨w, ⟨_, u, ?_, ?_⟩, fun y j p => ?_, ?_⟩
    · exact ((continuousAt_fst.eventually q).and z).mono fun y t h =>
         let k : y.2 ∈ L.fiber y.1 := t.1.sees ▸ (show y.2 ∈ M.fiber y.1 from h)
         (t.2 k).trans (congrArg vx (t.1.fr _ k))
    · rw[e.symm.fr _ i];exact c
    · rw[e.symm.fr _ j];exact a y (e.sees ▸ j) p
    unfold separated; rw [←e.sees];exact b
  intro x y i j m r
  obtain ⟨a, b⟩ := v.crossing _ _ (e.sees ▸ i) (e.sees ▸ j) m r
  unfold slope
  rw [e.symm.fr _ i, e.symm.fr _ j, ←e.sees]
  exact ⟨a, b⟩

theorem generic_of_separated_union
   (ι : Type)(f : ι→FramedCurve)(c : ∀i, (f i).GenericAt t)
   (d : ∀x ∈ L.fiber t, ∃i, x ∈ (f i).fiber t)
   (a : ∀i x, x ∈ (f i).fiber t→
       L.conormal (t, x) = (f i).conormal (t, x) ∧
        (vx ((f i).conormal (t, x)) = 0 → L.simpleFold (t, x)))
  (h : ∀i j x y, x ∈ (f i).fiber t→y ∈ (f j).fiber t→ x.1 = y.1 → i = j)
  (z : ∀i j, ¬RegularFiber (f i).curve t→ ¬RegularFiber (f j).curve t → i = j) :
   L.GenericAt t := by
 let W := fun L x y => ProjectionSingularity L (t, x) (t, y)
 have iss i x y (w : W (f i) x y) : ¬RegularFiber (f i).curve t := fun m =>
     let k := (regularFiber_params m).2 w.left w.right w.eq_y
     (regularFiber_params m).1 _ w.left (w.tangent_of_eq (Prod.ext rfl k))
 have ask x y (w : W L x y) : ∃ i, W (f i) x y := by
    obtain ⟨i, n⟩ := d x w.left
    obtain ⟨j, m⟩ := d y w.right
    cases h _ _ _ _ n m w.eq_y
    exact ⟨_, n, m, w.eq_x, w.eq_y, w.le_z, fun k => by rw[←(a _ _ n).1]; exact w.tangent_of_eq k⟩
 apply ProjectionSingularity.criterion
 · intro x y u v w b
   obtain ⟨i, n⟩ := ask _ _ w
   obtain ⟨j, m⟩ := ask _ _ b
   cases z _ _ (iss _ _ _ n) (iss _ _ _ m)
   exact (c i).uni n m
 intro x y w;obtain ⟨i, n⟩ := ask x y w
 constructor
 · rintro rfl
   rw [(a i x n.left).1]
   exact ⟨((c i).fold _ n.left (n.tangent_of_eq rfl)).1, (a i _ n.left).2 (n.tangent_of_eq rfl)⟩
 intro d; unfold slope;rw [(a i _ n.left).1, (a i _ n.right).1]
 exact ((c i).crossing _ _ n.left n.right d n.eq_y).1

end FramedCurve

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

structure AffineTime where
 toOrderIso : ℝ ≃o ℝ
 scale : ℝ
 pos : 0 < scale
 offset : ℝ
 form : ∀t, toOrderIso t = scale*t+offset

namespace AffineTime

instance : CoeFun AffineTime (fun _ => ℝ→ℝ) := ⟨fun p => p.toOrderIso⟩

variable (p : AffineTime)

def lift(x : SpaceTime) : SpaceTime := (p x.1, x.2)

def derivative(s : ℝ) : SpaceTime→L[ℝ] SpaceTime := (s • dt).prod (.snd ..)

lemma lift_eq(x : SpaceTime) : lift p x = derivative p.scale x+(p.offset, 0) :=
  Prod.ext (p.form _) (by simp[derivative, lift])

lemma hasFDerivAt_lift(x : SpaceTime) : HasFDerivAt p.lift (derivative p.scale) x := by
  rw [funext p.lift_eq]
  exact (derivative _).hasFDerivAt.add_const _

lemma smooth : ContDiff ℝ ∞ p.lift := by
  rw[funext p.lift_eq];fun_prop

lemma span {a b x} : p x ∈ Icc (p a) (p b) ↔ x ∈ Icc a b :=
 and_congr p.toOrderIso.le_iff_le p.toOrderIso.le_iff_le

def inverse : AffineTime where
 toOrderIso := p.toOrderIso.symm
 scale := p.scale⁻¹
 pos := inv_pos.mpr p.pos
 offset := -p.scale⁻¹*p.offset
 form := by
   intro t
   obtain ⟨t, rfl⟩ := p.toOrderIso.surjective t
   rw[p.toOrderIso.symm_apply_apply, p.form]
   field_simp [p.pos.ne'];ring

lemma right_inv {x} : p.lift (p.inverse.lift x) = x :=
  Prod.ext (p.toOrderIso.apply_symm_apply _) rfl

lemma left_inv {x} : p.inverse.lift (p.lift x) = x := Prod.ext (p.toOrderIso.symm_apply_apply _) rfl

lemma inj : Function.Injective p.lift := Function.LeftInverse.injective fun _ => p.left_inv

def one : AffineTime := ⟨.refl ℝ, 1, one_pos, 0, fun _ => by simp⟩

def pullback (W : FramedSurface) := W.pullback p.lift

variable {W Z : FramedSurface} {a b t l r x : ℝ}

structure AgreesAfterReparam (Z W : FramedSurface) (a b l r : ℝ) : Prop where
 ties : ∀ t ∈ Icc a b, ∀x ∈ Icc l r, ∀ᶠ y in 𝓝 x,
     ∀z, ((t, y, z) ∈ Z.support ↔ (p t, y, z) ∈ W.support) ∧
         ((t, y, z) ∈ Z.support → Z.conormal (t, y, z) = W.conormal (p t, y, z) ∘L derivative p.scale)

variable {p}

lemma agrees_pullback(Z : FramedSurface) : AgreesAfterReparam p (p.pullback Z) Z a b l r := by
 constructor;exact fun _ _ _ _ => Eventually.of_forall fun _ _ => ⟨Iff.rfl, fun _ => by
   change _ ∘L _ = _
   rw [(p.hasFDerivAt_lift _).fderiv]
   rfl⟩

lemma AgreesAfterReparam.leaves(h : AgreesAfterReparam p Z W a b l r)
   (d : t ∈ Icc a b)(e : x ∈ Icc l r) : ∀ᶠ y in 𝓝 x, FramedCurve.AgreeOnFiber (W.slice (p t))
     (Z.slice t) y :=
 (h.ties _ d _ e).mono fun y k =>
   ⟨Set.ext fun z => (k z).1.symm, fun z v => by
      change _ = (Z.conormal _ ∘L _);rw [(k z).2 ((k z).1.mpr v)];exact ContinuousLinearMap.ext fun _=>by simp [derivative,dt,FramedSurface.slice]⟩

lemma AgreesAfterReparam.boundaryStrands {A} (h : AgreesAfterReparam p Z W a b l r)
    (e : x ∈ Icc l r)
    (c : BoundaryStrands W (p a) (p b) x A) : BoundaryStrands Z a b x A := by
 have i t (v : t ∈ Icc a b) : OrderedFiber (Z.slice t).curve x A (boundaryPoint W x A (p t)) :=
    (h.leaves v e).self_of_nhds.view.sort (c.all _ (p.span.mpr v))
 constructor
 · intro t v;rw [show boundaryPoint Z x A t = _ from (i _ v).orderedPoint_eq];exact i t v
 intro j
 refine ((c.cont j).comp (p.toOrderIso.continuous.continuousOn)
    (fun _ v => p.span.mpr v)).congr fun t v => congrFun (i _ v).orderedPoint_eq j

lemma AgreesAfterReparam.coloredSlice {A B} {w : Word A B} {i f}
    (h : AgreesAfterReparam p Z W a b l r)
    (c : t ∈ Icc a b) (m : ColoredSlice W (p t) l r w f i) : ColoredSlice Z t l r w
      (f ∘ p.lift) i :=
 OrientedCurve.coloredReading_congr m fun _ d => (h.leaves c d).self_of_nhds.view

lemma AgreesAfterReparam.map(h : AgreesAfterReparam p Z W a b l r) (z : SpaceTime) :
 z ∈ Z.rectangle a b l r ↔ p.lift z ∈ W.rectangle (p a) (p b) l r := by
 rcases z with ⟨t, x, y⟩
 constructor
 · rintro ⟨⟨c, m⟩, d⟩; exact ⟨⟨p.span.mpr c, ((h.ties _ c _ d).self_of_nhds _).1.mp m⟩, d⟩
 rintro ⟨⟨c, m⟩, d⟩; exact ⟨⟨p.span.mp c, ((h.ties _ (p.span.mp c) _ d).self_of_nhds _).1.mpr m⟩, d⟩

lemma AgreesAfterReparam.rectangle_eq_image(h : AgreesAfterReparam p Z W a b l r) :
    Z.rectangle a b l r = p.inverse.lift '' W.rectangle (p a) (p b) l r :=
 Set.ext fun z => ⟨fun v => ⟨_, (h.map _).mp v, p.left_inv⟩, by
   rintro ⟨x, b, rfl⟩; rw [h.map, p.right_inv];exact b⟩

variable {A B : OrientedBoundary} {x y : Word A B}

lemma AgreesAfterReparam.extendsColors(h : AgreesAfterReparam p Z W a b l r) (d : a ≤ b) {f i j} :
 ExtendsColors W (p a) (p b) l r x y f i j ↔ ExtendsColors Z a b l r x y (f ∘ p.lift) i j := by
   constructor
   · exact fun k => ⟨ k.cont.comp p.smooth.continuous.continuousOn (fun z => (h.map z).mp),
       h.coloredSlice (left_mem_Icc.mpr d) k.bottom, h.coloredSlice (right_mem_Icc.mpr d) k.top ⟩
   intro k
   have r : ContinuousOn ((f ∘ p.lift) ∘ p.inverse.lift) (W.rectangle (p a) (p b) l r) :=
     k.cont.comp p.inverse.smooth.continuous.continuousOn (by rw [h.rectangle_eq_image];exact mapsTo_image ..)
   rw [Function.comp_assoc, show p.lift ∘ p.inverse.lift = id from funext fun _ => p.right_inv,
       f.comp_id] at r
   exact ⟨r, OrientedCurve.coloredReading_congr k.bottom
       (fun _ m => ((h.leaves (left_mem_Icc.mpr d) m).self_of_nhds.symm).view),
      OrientedCurve.coloredReading_congr k.top (fun _ m => ((h.leaves (right_mem_Icc.mpr d) m).self_of_nhds.symm).view)⟩

variable {M : MovieMap A B}

lemma AgreesAfterReparam.realizesMap (h : AgreesAfterReparam p Z W a b l r)
   (d : RealizesMap W (p a) (p b) l r M) (v : Z.genericOn a l r) (w : Z.genericOn b l r) :
   RealizesMap Z a b l r M := by
 let j := p.toOrderIso.lt_iff_lt.mp d.time_lt
 refine ⟨⟨j, h.boundaryStrands (left_mem_Icc.mpr d.wide.le) d.west, h.boundaryStrands
       (right_mem_Icc.mpr d.wide.le) d.east,
   OrientedCurve.scan_congr d.south (fun _ m => (h.leaves (left_mem_Icc.mpr j.le) m).self_of_nhds.view),
   OrientedCurve.scan_congr d.north (fun _ m => (h.leaves (right_mem_Icc.mpr j.le) m).self_of_nhds.view),
   v.ten, w.ten⟩, h.rectangle_eq_image ▸ d.eulerCount.image p.inverse.smooth.continuous.continuousOn p.inverse.inj.injOn,
   fun z => ?_, ?_, ?_⟩
 · obtain ⟨f, g⟩ := d.support z;exact ⟨_, (h.extendsColors j.le).mp g⟩
 · intro i j' f e n
   apply d.unique_coeff (i := i) (j := j') (f := f ∘ p.inverse.lift)
   · rw[h.extendsColors j.le, Function.comp_assoc,
     show p.inverse.lift ∘ p.lift = id from funext fun _ => p.left_inv, f.comp_id];exact e
   intro g t z m
   let u := n _ ((h.extendsColors j.le).mp t) ((h.rectangle_eq_image.symm ▸ (mem_image_of_mem p.inverse.lift m)))
   simpa only [Function.comp_apply, right_inv] using u
 intro i j' f e
 apply d.degree_eq (f := f ∘ p.inverse.lift)
 rw[h.extendsColors j.le, Function.comp_assoc,
     show p.inverse.lift ∘ p.lift = id from funext fun _ => p.left_inv, f.comp_id];exact e

lemma derivative_injective(h : 0 < p.scale) : Function.Injective (derivative p.scale) :=
   fun _ _ e => let a := congrArg Prod.fst e;let b := congrArg Prod.snd e; Prod.ext (mul_left_cancel₀ h.ne' a) b

/-- Preserving thin under affine time change. -/
lemma AgreesAfterReparam.thin (h : AgreesAfterReparam p Z W a b l r)
    (g : AdmitsProjection W (p a) (p b) l r) : AdmitsProjection Z a b l r := by
   obtain ⟨d, u, v⟩ := g
   let d' : ProjectionParameters := ⟨d.timeTilt/p.scale, d.depthTilt, d.horizontalTilt⟩
   have f (x y)(e : d'.projection x = d'.projection y) :
        d.projection (derivative p.scale x) = d.projection (derivative p.scale y) := by
     have m := congrArg Prod.snd e
     refine Prod.ext ?_ m
     have i := congrArg Prod.fst e
     simp [ProjectionParameters.projection, dt, dx, derivative, d'] at i ⊢
     field_simp [p.pos.ne'] at i
     linarith
   have n : MapsTo p.lift (Z.support∩cube a b l r) (W.support∩cube (p a) (p b) l r) := by
     intro x m;obtain ⟨⟨q, z⟩, b⟩ := (h.map x).mp ⟨⟨m.2.1, m.1⟩, m.2.2⟩
     exact ⟨z, q, b⟩
   refine ⟨d', ?_, fun x k y j g => ?_⟩
   · rintro ⟨t, x, y⟩ ⟨m, i, b⟩ z q r
     rw[((h.ties _ i _ b).self_of_nhds _).2 m] at q
     apply derivative_injective p.pos
     rw[map_zero]
     apply u (p.lift (t, x, y)) (n ⟨m, i, b⟩) _ q
     simpa using f z 0 (by simpa)
   apply p.inj (v (n k) (n j) ?_)
   rw[p.lift_eq, p.lift_eq, map_add, map_add, f x y g]

lemma AgreesAfterReparam.sub {c d s u}
    (h : AgreesAfterReparam p Z W a b l r)(j : a ≤ c)(k : d ≤ b)(w : l ≤ s)(m : u ≤ r) :
    AgreesAfterReparam p Z W c d s u := ⟨fun _ t _ x => h.ties _ (Icc_subset_Icc j k t) _
        (Icc_subset_Icc w m x)⟩

lemma AgreesAfterReparam.genericOn {t} (h : AgreesAfterReparam p Z W a b l r) (i : t ∈ Icc a b)
    (g : W.genericOn (p t) l r) : Z.genericOn t l r :=
 fun _ x => FramedCurve.generic_of_agreement (g _ x) (h.leaves i x)

lemma tiles' (d : TiledMap true W a b l r M) :
 AgreesAfterReparam p Z W (p.toOrderIso.symm a) (p.toOrderIso.symm b) l r →
 TiledMap true Z (p.toOrderIso.symm a) (p.toOrderIso.symm b) l r M := by
 induction d with
 | @single a b l r _ _ _ d e g=>
   intro m
   obtain ⟨y, z⟩ := g rfl
   let h := p.toOrderIso.symm.monotone d.time_lt.le
   rw[←p.toOrderIso.apply_symm_apply a] at d e y
   rw [←p.toOrderIso.apply_symm_apply b] at d e z
   let u := m.genericOn (left_mem_Icc.mpr h) y
   let w := m.genericOn (right_mem_Icc.mpr h) z
   exact .single (m.realizesMap d u w) (m.thin e) (fun _ => ⟨u, w⟩)
 | row v w i j=>exact fun h=>
             (.row (i (h.sub le_rfl le_rfl le_rfl w.wide.le))
           (j (h.sub le_rfl le_rfl v.wide.le le_rfl)))
 | v v w i j =>exact fun h=>
             (.v (i (h.sub le_rfl (p.toOrderIso.symm.monotone w.lt.le) le_rfl le_rfl))
         (j (h.sub (p.toOrderIso.symm.monotone v.lt.le) le_rfl le_rfl le_rfl)))
 | eqv _ e i=>exact fun h =>(i h).eqv e

lemma AgreesAfterReparam.tiledMap (d : AgreesAfterReparam p Z W a b l r)
    (v : TiledMap true W (p a) (p b) l r M) :
   TiledMap true Z a b l r M := by
 have h := tiles' (p := p) (Z := Z) v
 rw [p.toOrderIso.symm_apply_apply, p.toOrderIso.symm_apply_apply] at h
 exact h d

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

lemma regularMovie {σ : J→FramedSurface} {j : J} (h : RegularMovie σ j (p a) (p b)) :
  RegularMovie (fun i => p.pullback (σ i)) j a b := by
 let s := p.toOrderIso.lt_iff_lt.mp h.span
 refine ⟨ fun t u => ?_, s, (fun x => FramedCurve.generic_of_agreement (h.begin x)
       ((agrees_pullback _).leaves (a := a)
     (b := a) (l := x) (r := x) (left_mem_Icc.mpr le_rfl) (left_mem_Icc.mpr le_rfl))),
    fun x => FramedCurve.generic_of_agreement (h.end_ x) ((agrees_pullback _).leaves (a := b)
     (b := b) (l := x) (r := x) (left_mem_Icc.mpr le_rfl) (left_mem_Icc.mpr le_rfl))⟩
 obtain ⟨K, k, d⟩ := (h.regularSlab _ (p.span.mpr u)).upperCompact.locally_compact_bound
 refine RegularSlice.of_framedLocus (fun v => ?_) ⟨K, k, ((continuous_fst.prodMk
    (p.toOrderIso.continuous.comp continuous_snd) : Continuous (fun x : J×ℝ => (x.1, p x.2)))
    |>.continuousAt (x := (j, t))).eventually d⟩
 exact ((h.regularSlab _ (p.span.mpr u)).framedLocus v).pullback (r := id)
    (l := fun _ => p.lift) (Eventually.of_forall fun _ => contDiffAt_id)
    (Eventually.of_forall fun _ => p.smooth.contDiffAt.comp _ contDiffAt_snd)
    (by
      rw[(p.hasFDerivAt_lift (t, v)).fderiv]
      exact LinearMap.injective_iff_surjective.mp (derivative_injective p.pos))

lemma closedMovieMap {i : ClosedMap} (h : ClosedMovieMap W (p a) (p b) i) :
 ClosedMovieMap (p.pullback W) a b i := by
 obtain ⟨_, ⟨σ, r, rfl, rfl⟩, l, w, d, k⟩ := h
 have B : Encloses (p.pullback (σ 1)) a b l w :=
     ⟨fun _ m => d.1 (p.lift _) ⟨p.span.mpr m.1, m.2⟩,
      fun _ m => d.2 (p.lift _) ⟨p.span.mpr m.1, m.2⟩⟩
 exact ⟨_, ⟨fun y => p.pullback (σ y), fun j e => regularMovie
       (show RegularMovie σ j _ _ from r j e), rfl, rfl⟩,
     _, _, B, (agrees_pullback _).tiledMap k⟩

end AffineTime

end

end OAI.Geometry.Skein.Projection
