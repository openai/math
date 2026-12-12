import OAI.Geometry.DifferentialTopology.Surgery.PairedGropes

/-!
Glue translations in normal coordinates that agree near the overlap. Small translations separate
compact sets at distinct heights.
-/

/-! Local height translations and disjoint parallel copies. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

/-- A local height with prescribed translation. -/
structure HeightShift where
 height : ComplexPlanePair→ℝ
 translate : ℝ×ComplexPlanePair→ComplexPlanePair

namespace HeightShift

structure TranslatesNear (q : HeightShift) (x : ComplexPlanePair) : Prop where
 smoothAt : SmoothAt q.translate (0, x)
 initial : (fun y => q.translate (0, y))=ᶠ[𝓝 x] id
 lifts_height : ∀ᶠz in 𝓝 (0, x), q.height (q.translate z) = q.height z.2+z.1

structure MovesOff (q : HeightShift) (K L : Set ComplexPlanePair) : Prop where
   translatesNear : ∀x ∈ K, q.TranslatesNear x
   zero_near : ∀x ∈ K, ∀ᶠy in 𝓝 x, y ∈ L→q.height y = 0

def agrees (q r : HeightShift) (x : ComplexPlanePair) : Prop :=
  q.height=ᶠ[𝓝 x] r.height ∧ q.translate=ᶠ[𝓝 (0, x)] r.translate

variable {K L A B : Set ComplexPlanePair} {q r p : HeightShift} {x : ComplexPlanePair}

lemma agrees.refl(q : HeightShift) (x : ComplexPlanePair) : q.agrees q x :=
  ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩

lemma agrees.symm (h : q.agrees r x) : r.agrees q x := ⟨h.1.symm, h.2.symm⟩

lemma agrees.trans (h : q.agrees r x) (i : r.agrees p x) : q.agrees p x :=
  ⟨h.1.trans i.1, h.2.trans i.2⟩

@[simp] lemma TranslatesNear.zero(b : q.TranslatesNear x) : q.translate (0, x) = x :=
  b.initial.self_of_nhds

lemma TranslatesNear.congr (b : q.TranslatesNear x) (d : r.agrees q x) : r.TranslatesNear x := by
 refine ⟨b.smoothAt.congr d.2, (d.2.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)).trans
     b.initial, ?_⟩
 filter_upwards[b.lifts_height, d.2, (show Tendsto q.translate (𝓝 (0, x)) (𝓝 x) by nth_rewrite 2 [←b.zero];exact b.smoothAt.cont).eventually d.1,
    tendsto_id.snd_nhds.eventually d.1] with z g h t u
 simp only[id] at u; rw[h, t, u, g]

lemma MovesOff.congr (s : q.MovesOff K L) (e : ∀x ∈ K, r.agrees q x) : r.MovesOff K L :=
 ⟨fun x m => (s.translatesNear x m).congr (e x m), fun x m => ((s.zero_near x m).and (e x m).1).mono
     fun _ h i => h.2.trans (h.1 i)⟩

def AgreeOn (r q : HeightShift) (K : Set ComplexPlanePair) : Prop := ∀x ∈ K, r.agrees q x

lemma glue (k : IsCompact K) (a : IsCompact A)
    (e : ∀x ∈ K∩A, q.agrees r x) :
    ∃p : HeightShift, p.AgreeOn q K ∧ p.AgreeOn r A := by
 obtain ⟨b, x, y⟩ := glue_germs k a (fun u h => (e u h).1)
 obtain ⟨g, j, i⟩ := glue_germs (isCompact_singleton (x := (0 : ℝ))|>.prod k)
   (isCompact_singleton (x := (0 : ℝ))|>.prod a) (by
    rintro ⟨_, x⟩ ⟨⟨rfl, n⟩, ⟨-, m⟩⟩; exact (e x ⟨n, m⟩).2)
 refine ⟨⟨b, g⟩, fun w m => ?_, fun w m => ?_⟩
 · exact ⟨x.filter_mono (nhds_le_nhdsSet m), j.filter_mono (nhds_le_nhdsSet ⟨rfl, m⟩)⟩
 exact ⟨y.filter_mono (nhds_le_nhdsSet m), i.filter_mono (nhds_le_nhdsSet ⟨rfl, m⟩)⟩

lemma MovesOff.combine (s : q.MovesOff K L) (h : q.MovesOff A B)
    (l : IsClosed L)(b : IsClosed B)
    (m : K∩ B ⊆ A)(n : A∩L ⊆ K) : q.MovesOff (K∪A) (L∪B) := by
 have w : ∀x ∈ K∪A, ∀ᶠy in 𝓝 x, y ∈ L→q.height y = 0 := by
   rintro x t
   by_cases g : x ∈ L
   · exact s.zero_near x (t.elim id (fun a => n ⟨a, g⟩))
   filter_upwards[l.compl_mem_nhds g] with y r t using False.elim (r t)
 have z : ∀x ∈ K∪A, ∀ᶠy in 𝓝 x, y ∈ B→q.height y = 0 := by
   rintro x t
   by_cases g : x ∈ B
   · exact h.zero_near x (t.elim (fun a => m ⟨a, g⟩) id)
   filter_upwards[b.compl_mem_nhds g] with y r t using False.elim (r t)
 exact ⟨fun x e => e.elim (s.translatesNear x) (h.translatesNear x),
     fun x e => ((w x e).and (z x e)).mono fun _ ⟨a, b⟩ f => f.elim a b⟩

lemma MovesOff.glue (s : q.MovesOff K L) (h : r.MovesOff A B)
 (k : IsCompact K)(l : IsCompact L)(a : IsCompact A)(b : IsCompact B)
 (m : K∩B ⊆ A)(n : A∩L ⊆ K)
 (e : ∀x ∈ K∩A, q.agrees r x) :
 ∃p : HeightShift, MovesOff p (K∪A) (L∪B) ∧ p.AgreeOn q K ∧ p.AgreeOn r A := by
 obtain ⟨p, g, i⟩ := HeightShift.glue k a e
 exact ⟨p, (s.congr g).combine (h.congr i) l.isClosed b.isClosed m n, g, i⟩

lemma glue_family {I : Type}[Finite I] {T U : I→Set ComplexPlanePair} {g : I→HeightShift}
  (s : ∀i, MovesOff (g i) (T i) (U i))
  (k : ∀i, IsCompact (T i))(l : ∀i, IsCompact (U i))
  (m : ∀i j, T i∩U j ⊆ T j)
  (e : ∀i j, ∀x ∈ T i∩T j, (g i).agrees (g j) x) :
  ∃p : HeightShift, p.MovesOff (⋃i, T i) (⋃i, U i) ∧ ∀i, p.AgreeOn (g i) (T i) := by
 suffices ∀A :
     Set I, ∃p : HeightShift, p.MovesOff (⋃i ∈ A, T i) (⋃i ∈ A, U i) ∧ ∀i ∈ A,
       p.AgreeOn (g i) (T i) by
    simpa using this univ
 intro A
 induction A, A.toFinite using Set.Finite.induction_on with
 | empty =>

   refine ⟨⟨0, 0⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp
 | @insert j A _ _ H=>
   obtain ⟨q, a, i⟩ := H
   rw [biUnion_insert, biUnion_insert]
   obtain ⟨p, w, d, f⟩ := (s j).glue a (k j) (l j)
     ((toFinite A).isCompact_biUnion (fun i _ => k i))
     ((toFinite A).isCompact_biUnion (fun i _ => l i))
     (fun y ⟨u, v⟩ => by obtain ⟨t, c, h⟩ := mem_iUnion₂.mp v;exact mem_iUnion₂.mpr ⟨t, c, m j t ⟨u, h⟩⟩)
     (fun _ ⟨u, v⟩ => by obtain ⟨t, c, h⟩ := mem_iUnion₂.mp u;exact m t j ⟨h, v⟩)
     (fun y ⟨u, v⟩ => by obtain ⟨t, c, h⟩ := mem_iUnion₂.mp v; exact (e j t y ⟨u, h⟩).trans (i t c y h).symm)
   exact ⟨p, w, forall_mem_insert.mpr ⟨d, fun r g x h =>
       (f x (mem_iUnion₂.mpr ⟨r, g, h⟩)).trans (i r g x h)⟩⟩

structure Smooth(q : HeightShift) : Prop where
   smoothAt : ∀z, SmoothAt q.translate z
   initial : ∀x, q.translate (0, x) = x

lemma MovesOff.extend (s : q.MovesOff K L) (k : IsCompact K) :
    ∃r : HeightShift, r.MovesOff K L ∧ r.AgreeOn q K ∧ r.Smooth := by
 obtain ⟨b, w, m, t⟩ := exists_smoothCutoff (isCompact_singleton (x := (0 : ℝ))|>.prod k)
   (p := SmoothAt q.translate) (by rintro ⟨_, _⟩ ⟨rfl, n⟩; exact (s.translatesNear _ n).smoothAt.eventually)
 let h := blend b (Prod.snd) q.translate
 let r : HeightShift := ⟨q.height, fun z => z.2 - h (0, z.2) + h z⟩
 have u : r.AgreeOn q K := by
   intro x n
   have v : h =ᶠ[𝓝 (0, x)] q.translate := (eventually_nhdsSet_iff_forall.mp m (0, x) ⟨rfl, n⟩).mono
      fun _ e=>by simp [h,blend,e]
   refine ⟨EventuallyEq.rfl, ?_⟩
   filter_upwards[v, v.comp_tendsto (tendsto_const_nhds.prodMk_nhds continuous_snd.continuousAt),
     (s.translatesNear x n).initial.comp_tendsto continuous_snd.continuousAt] with z g f e
   simp only [comp_apply, id_eq] at f e
   change z.2 - h (0, z.2) + h z = _
   simp[g, f, e]
 refine ⟨r, s.congr u, u, fun z => ?_, fun x => sub_add_cancel ..⟩
 have : ∀x, SmoothAt h x := fun _ => w.blend_off_smoothAt (by fun_prop) _ (t _)
 change SmoothAt (fun z : ℝ×ComplexPlanePair => z.2 - h (0, z.2) + h z) z
 fun_prop

def step (q : HeightShift) (s : ℝ) (x : ComplexPlanePair) : ComplexPlanePair := q.translate (s, x)

lemma Smooth.translate_zero (h : q.Smooth) : q.step 0 = id := funext h.initial

lemma Smooth.smoothAt_step (h : q.Smooth) (s : ℝ) (x : ComplexPlanePair) : SmoothAt (q.step s) x :=
  (h.smoothAt (s, x)).right

lemma TranslatesNear.height_eq
 (s : q.MovesOff K L)(a : x ∈ K) :
    ∀ᶠz in 𝓝 (0, x), z.2 ∈ L→q.height (q.translate z) = z.1 := by
 filter_upwards[(s.translatesNear x a).lifts_height, continuous_snd.continuousAt.eventually
     (s.zero_near x a)] with z h g t
 rw[h, g t, zero_add]

lemma Smooth.tendsto(h : q.Smooth) (x : ComplexPlanePair) :
    Tendsto q.translate (𝓝 (0, x)) (𝓝 x) := by
 nth_rewrite 2 [← h.initial x]; exact (h.smoothAt _).cont

lemma MovesOff.separate (s : q.MovesOff K L) (h : q.Smooth)
   (d : IsCompact A)(e : IsCompact B)(u : A ⊆ L)(v : B ⊆ L)(t : A∩B ⊆ K) :
   ∀ᶠp in 𝓝 (0 : ℝ×ℝ), p.1 ≠ p.2→ Disjoint (q.step p.1 '' A) (q.step p.2 '' B) := by
 suffices b : ∀x ∈ A×ˢB, ∀ᶠz in 𝓝 ((0 : ℝ×ℝ), x),
     z.2 ∈ A×ˢB → q.step z.1.1 z.2.1 = q.step z.1.2 z.2.2 → z.1.1 = z.1.2 by
   have a : ∀ᶠp in 𝓝 (0 : ℝ×ℝ), ∀x ∈ A×ˢB, x ∈ A×ˢB →
       q.step p.1 x.1 = q.step p.2 x.2→p.1 = p.2 := (OAI.Topology.Compactness.eventually_forall_of_prod_nhds (d.prod e)) b
   filter_upwards[a] with p r n
   refine disjoint_left.2 ?_
   rintro _ ⟨y, a, rfl⟩ ⟨x, b, e⟩;exact n (r (y, x) ⟨a, b⟩ ⟨a, b⟩ e.symm)
 rintro ⟨x, y⟩ ⟨l, m⟩
 let f := 𝓝 ((0 : ℝ×ℝ), x, y)
 have α : Tendsto (fun z => (z.1.1, z.2.1)) f (𝓝 ((0 : ℝ), x)) := by
   exact tendsto_id.fst_nhds.fst_nhds.prodMk_nhds tendsto_id.snd_nhds.fst_nhds
 have β : Tendsto (fun z => (z.1.2, z.2.2)) f (𝓝 ((0 : ℝ), y)) := by
   exact tendsto_id.fst_nhds.snd_nhds.prodMk_nhds tendsto_id.snd_nhds.snd_nhds
 by_cases g : x = y
 · subst y
   filter_upwards[α.eventually (TranslatesNear.height_eq s (t ⟨l, m⟩)),
       β.eventually (TranslatesNear.height_eq s (t ⟨l, m⟩))]
      with z b c w j
   exact (b (u w.1)).symm.trans ((congrArg q.height j).trans (c (v w.2)))
 filter_upwards[(((h.tendsto x).comp α).sub ((h.tendsto y).comp β)).eventually_ne
     (sub_ne_zero.mpr g)]
   with z n _ j using False.elim (n (sub_eq_zero.2 j))

end HeightShift

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! The equivariant incoming chart. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

namespace HeightShift

def shiftNormal (t : ℝ) (z : X× ℂ) : X× ℂ := (z.1, z.2+Complex.I*t)

omit [TopologicalSpace X] [SmoothRetract X] in
@[simp] lemma shiftNormal_zero (z : X× ℂ) : shiftNormal 0 z = z := by simp[shiftNormal]

omit [TopologicalSpace X] [SmoothRetract X] in
@[simp] lemma shiftNormal_im (t : ℝ) (z : X× ℂ) : (shiftNormal t z).2.im = z.2.im+t := by
  simp[shiftNormal]

omit [SmoothRetract X] in
lemma shiftNormal_near(z : X× ℂ) :
  Tendsto (fun p : ℝ×(X× ℂ) => shiftNormal p.1 p.2) (𝓝 (0, z)) (𝓝 z) := by
 nth_rewrite 2 [← shiftNormal_zero z]
 exact (show Continuous (fun p : ℝ×(X× ℂ) => shiftNormal p.1 p.2) by unfold shiftNormal;fun_prop).continuousAt

structure AdaptedChartAt (q : HeightShift) (f : X× ℂ→ComplexPlanePair) (z : X× ℂ) : Prop where
   regularAt : RegularAt f z
   height_eq : ∀ᶠw in 𝓝 z, q.height (f w) = w.2.im
   equivariant : ∀ᶠs in 𝓝 (0, z), q.translate (s.1, f s.2) = f (shiftNormal s.1 s.2)

variable {q r : HeightShift} {f g : X× ℂ→ComplexPlanePair} {z : X× ℂ}

lemma AdaptedChartAt.agree (a : AdaptedChartAt q f z) (b : AdaptedChartAt r f z) :
    q.agrees r (f z) := by
 refine ⟨a.regularAt.eventuallyEq_of_comp (?_), (show RegularAt (Prod.map (id : ℝ→ℝ) f) (0, z) by
     exact (RegularAt.id _).prodMap a.regularAt).eventuallyEq_of_comp ?_⟩

 · filter_upwards[a.height_eq, b.height_eq] with p x y using x.trans y.symm
 · filter_upwards[a.equivariant, b.equivariant] with p x y using x.trans y.symm

lemma AdaptedChartAt.replace (a : AdaptedChartAt q f z) (d : r.agrees q (f z)) :
    AdaptedChartAt r f z := by
 refine ⟨a.regularAt, ?_, ?_⟩
 · filter_upwards[a.height_eq, d.1.comp_tendsto a.regularAt.smoothAt.cont] with p x y using y.trans
     x
 filter_upwards[a.equivariant, d.2.comp_tendsto (continuous_fst.continuousAt.prodMk_nhds
     (a.regularAt.smoothAt.cont.comp continuous_snd.continuousAt))] with p x y using y.trans x

lemma AdaptedChartAt.congr (a : AdaptedChartAt q f z) (e : g=ᶠ[𝓝 z] f) : AdaptedChartAt q g z := by
 refine ⟨a.regularAt.congr e, ?_, ?_⟩
 · filter_upwards[a.height_eq, e] with p h t; rw [t, h]
 filter_upwards[a.equivariant, continuous_snd.continuousAt.eventually e,
     (shiftNormal_near _).eventually e] with p h t u
 rw[t, u, h]

variable {k : ComplexPlanePair→X× ℂ}

def inChart (f : X× ℂ→ComplexPlanePair) (k : ComplexPlanePair→X× ℂ) : HeightShift :=
 ⟨fun y => (k y).2.im, fun z => f (shiftNormal z.1 (k z.2))⟩

lemma inChart_in(a : SmoothInverseAt f k z) : (inChart f k).AdaptedChartAt f z := by
 refine ⟨a.regularAt, ?_, ?_⟩
 · exact a.left.mono fun w e => congrArg (fun w : X× ℂ => w.2.im) e
 filter_upwards[continuous_snd.continuousAt.eventually a.left] with p d
 change k (f _) = p.2 at d
 change f (shiftNormal _ (k (f p.2))) = _
 rw[d]

lemma smoothAt_shiftNormal (s : ℝ×(X× ℂ)) :
    SmoothAt (fun p : ℝ×(X× ℂ) => shiftNormal p.1 p.2) s := by
 rw[show (fun p : ℝ×(X× ℂ) => shiftNormal p.1 p.2) = fun p => (p.2.1, p.2.2+p.1 • Complex.I) by
    ext p; all_goals simp [shiftNormal, Complex.real_smul, mul_comm]]
 fun_prop

lemma inChart_translatesNear (a : SmoothInverseAt f k z) : TranslatesNear (inChart f k) (f z) := by
 have b : SmoothAt (fun p : ℝ×ComplexPlanePair => shiftNormal p.1 (k p.2)) (0, f z) :=
    (show SmoothAt (fun p : ℝ×ComplexPlanePair => (p.1, k p.2)) (0, f z) from
         (SmoothAt.fst _).mk ((SmoothAt.snd _).compWith a.smooth_inverse)).compWith (smoothAt_shiftNormal _)
 have g : shiftNormal 0 (k (f z)) = z := (shiftNormal_zero _).trans a.left_apply
 refine ⟨b.compWith (show SmoothAt f (shiftNormal 0 (k (f z))) from g.symm ▸ a.smoothAt), ?_, ?_⟩
 · filter_upwards [a.right] with y h
   change f (shiftNormal 0 _) = _;rw[shiftNormal_zero];exact h
 have t : Tendsto (fun p : ℝ×ComplexPlanePair => shiftNormal p.1 (k p.2)) (𝓝 (0, f z)) (𝓝 z) := by
   nth_rewrite 2 [←g];exact b.cont.tendsto
 filter_upwards[t.eventually a.left] with p h
 change k (f (shiftNormal p.1 (k p.2))) = shiftNormal _ _ at h
 change (k (f _)).2.im = (k p.2).2.im+p.1
 rw[h, shiftNormal_im]

lemma AdaptedChartAt.translatesNear(a : q.AdaptedChartAt f z) : TranslatesNear q (f z) := by
  obtain ⟨k, t⟩ := a.regularAt.smoothInverseAt
  exact (inChart_translatesNear t).congr (a.agree (inChart_in t))

lemma exists_translation [Nonempty X] {K : Set (X× ℂ)}
     (s : InjectiveRegularOn f K)(c : IsCompact K)(u : ∀x ∈ K, x.2.im = 0) :
     ∃q : HeightShift, (∀x ∈ K, q.AdaptedChartAt f x) ∧ q.MovesOff (f '' K) (f '' K) := by
 obtain ⟨k, t⟩ := s.toInjectiveImmersionOn.smoothLeftInverseAt c
 have a x (m : x ∈ K) := inChart_in ((t x m).partner (s.regularAt x m).dim_eq)
 exact ⟨_, a, fun _ ⟨x, m, e⟩ => e▸(a x m).translatesNear, fun _ _ => Eventually.of_forall fun _
     ⟨x, m, e⟩ =>
   e▸((a x m).height_eq.self_of_nhds.trans (u _ m))⟩

structure Equivariant (g : X× ℂ→Y× ℂ) : Prop where
 preserves_height : ∀z, (g z).2.im = z.2.im
 commutes : ∀t z, g (shiftNormal t z) = shiftNormal t (g z)

/-- A coordinate change preserving height and commuting with vertical translation. -/
lemma AdaptedChartAt.along
  {u : X× ℂ→Y× ℂ}{w : Y× ℂ→ComplexPlanePair}
  (a : q.AdaptedChartAt w (u z))(b : RegularAt u z)(t : Equivariant u) :
  q.AdaptedChartAt (w∘u) z := by
 refine ⟨b.compWith a.regularAt, ?_, ?_⟩
 · filter_upwards[b.smoothAt.cont.eventually a.height_eq] with p h using h.trans
     (t.preserves_height _)
 filter_upwards[(continuous_fst.continuousAt.prodMk_nhds
   (b.smoothAt.cont.comp continuous_snd.continuousAt)).eventually a.equivariant] with p h
 rw[comp_apply, comp_apply, t.commutes];exact h

omit [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] in
lemma Equivariant.prodMap (v : X→Y) : Equivariant (Prod.map v id) :=
 ⟨fun _ => rfl, fun _ _ => rfl⟩

abbrev AdaptedRoot (q : HeightShift) (g : FramedLoop) := ∀z ∈ rootCircle, q.AdaptedChartAt g.chart z

lemma AdaptedRoot.congr {x y : FramedLoop} (a : q.AdaptedRoot x)
    (d : AgreesNearCircle y.chart x.chart) :
    q.AdaptedRoot y :=
 fun z m => (a z m).congr (Eventually.filter_mono (nhds_le_nhdsSet m) d)

lemma AdaptedRoot.agreeOn {x : FramedLoop} (a : q.AdaptedRoot x) (b : r.AdaptedRoot x) :
  q.AgreeOn r x.image := fun _ ⟨z, m, e⟩ => e▸(a z m).agree (b z m)

lemma AdaptedRoot.replace {x : FramedLoop} (a : q.AdaptedRoot x) (d : r.AgreeOn q x.image) :
    r.AdaptedRoot x :=
 fun z m => (a z m).replace (d _ ⟨z, m, rfl⟩)

end HeightShift

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma TorusAxis.equivariant(r : TorusAxis) : HeightShift.Equivariant r.collarChart := by
 refine ⟨fun _ => rfl, fun s z => Prod.ext ?_ (Complex.ext ?_ ?_)⟩ <;> simp [HeightShift.shiftNormal, collarChart]

lemma HeightShift.Equivariant.comp {X Y Z : Type}
    {f : X × ℂ→Y × ℂ}{g : Y × ℂ→Z × ℂ}
 (a : HeightShift.Equivariant f)(b : HeightShift.Equivariant g) : HeightShift.Equivariant (g∘f) :=
    ⟨fun x => (b.preserves_height _).trans (a.preserves_height _), by intro t z;rw[comp_apply, comp_apply, a.commutes, b.commutes]⟩

namespace FramedSurface
variable (t : FramedSurface) {q : HeightShift}

def AdaptedShift (q : HeightShift) : Prop := ∀x ∈ t.base.zeroSection, q.AdaptedChartAt t.chart x

lemma exists_shift : ∃q, t.AdaptedShift q ∧ q.MovesOff t.support t.support := by
 rw[t.support_eq]
 apply HeightShift.exists_translation t.regular t.base.isCompact_zeroSection
 rintro ⟨x, y⟩ ⟨_, rfl⟩;rfl

variable {t : FramedSurface}

lemma AdaptedShift.root (m : t.AdaptedShift q) : q.AdaptedRoot t.root := fun _ i =>
  (m _ (t.base.entrance_on i)).along (t.base.entrance_rootCircle.regularAt _ i) (.prodMap _)

lemma AdaptedShift.adapted_exit (m : t.AdaptedShift q) (i : t.AxisIndex) (u : t.twist i = 1) :
    q.AdaptedRoot (t.exit i) := by
 intro z x
 rw[t.exit_eq]
 apply HeightShift.AdaptedChartAt.along (m _ (t.base.outlet_mapsTo i.2 i.1.prop x))
    ((t.base.injectiveRegularOn_exitChart i.2 i.1.prop (t.smooth_twists _ i.1.prop i.2)).regularAt _ x)
 unfold twist at u
 rw[u, PuncturedDisk.exitChart, twistNormal_one, comp_id];exact i.2.equivariant.comp (.prodMap _)

/-- A capped branch may have a nontrivial twist. -/
lemma AdaptedShift.zero_near (m : t.AdaptedShift q) (i : t.AxisIndex)
   {L : Set ComplexPlanePair}{B : Set ℂ}
   (w : CollarGerm (t.exit i) L B)
   {x : ComplexPlanePair}(h : x ∈ (t.exit i).image) :
   ∀ᶠy in 𝓝 x, y ∈ L→q.height y = 0 := by
 obtain ⟨z, n, rfl⟩ := h
 let l := t.base.exitChart i.1 i.2 (t.twist i)
 have a : q.AdaptedChartAt t.chart (l z) := m _ (t.base.outlet_mapsTo i.2 i.1.prop n)
 have b : (ContinuousAt l z) :=
    ((t.base.injectiveRegularOn_exitChart i.2 i.1.prop (t.smooth_twists _ i.1.prop i.2)).smoothAt _ n).cont
 filter_upwards[((t.exit i).regular.regularAt _ n).image_mem_nhds <| inter_mem (w _ n) (b.eventually a.height_eq)] with x m u
 obtain ⟨⟨k, d⟩, ⟨p, r⟩, rfl⟩ := m
 obtain ⟨_, rfl⟩ := p.mp u
 change q.height (t.chart (t.base.exitChart _ _ _ _)) = (t.base.exitChart _ _ _ _).2.im at r
 exact r.trans (by simp[t.base.exitChart_on_base])

end FramedSurface

namespace GropeStage
variable {m : StageKind} (r : GropeStage m)

lemma exists_shift : ∃q : HeightShift, q.MovesOff r.surface.support r.support ∧
  q.AdaptedRoot r.surface.root ∧ ∀i : r.FreeTip, q.AdaptedRoot (r.boundaryAt i) := by
 obtain ⟨q, M, s⟩ := r.surface.exists_shift
 refine ⟨q, ?_, M.root, fun i => M.adapted_exit _ (r.untwisted_tip _ i.prop)⟩
 by_cases e : m=.capped
 case neg=> rwa [r.support_of_plain e]
 rw [r.support_of_capped e, biUnion_eq_iUnion]
 refine ⟨s.translatesNear, ?_⟩
 intro x u
 have b(p : r.surface.base.patches) : ∀ᶠy in 𝓝 x, y ∈ (r.cap p).support→q.height y = 0 := by
   by_cases v : x ∈ (r.cap p).support
   case neg=> filter_upwards[(r.cap p).isCompact_support.isClosed.compl_mem_nhds v] with y n w using False.elim (n w)
   have h := r.root_agrees e p
   apply M.zero_near (p,.first) ((r.cap p).root_germ.congr h.sym)
   rw[←h.Z_eq, ←r.meets_cap e p.prop];exact ⟨u, v⟩
 filter_upwards[eventually_all.mpr b, s.zero_near x u] with y h k i
 rcases i with i|i
 · exact k i
 obtain ⟨p, j⟩ := mem_iUnion.mp i;exact h p j

end GropeStage

lemma HeightShift.AgreeOn.mono {q g : HeightShift} {K L : Set ComplexPlanePair} (a : AgreeOn q g K)
    (b : L ⊆ K) :
    AgreeOn q g L :=
 fun x m => a x (b m)

lemma HeightShift.AgreeOn.trans {q r p : HeightShift} {K : Set ComplexPlanePair} (a : AgreeOn q r K)
    (b : AgreeOn r p K) :
    AgreeOn q p K :=
 fun x m => (a x m).trans (b x m)

namespace Grope

lemma enter_seams(x : Grope) : x.root.image ⊆ x.seams := by
 cases x with
 | leaf=> exact .rfl
 | attach r _ => exact r.surface.root_subset.trans subset_union_left

lemma boundaryAt_seams(x : Grope) (j : x.TipIndex) : (x.boundaryAt j).image ⊆ x.seams := by
 induction x with
 | leaf =>exact .rfl
 | attach r h IH => exact ((IH _ j.2).trans
     ((subset_iUnion (fun i => (h i).seams) j.1).trans subset_union_right))

variable {x : Grope}

lemma Embedded.exists_adapted_shift(a : x.Embedded) :
   ∃q : HeightShift, q.MovesOff x.seams x.support ∧ q.AdaptedRoot x.root ∧ ∀i : x.TipIndex,
     q.AdaptedRoot (x.boundaryAt i) := by
 induction x with
 | leaf g=>
   obtain ⟨q, e, h⟩ := HeightShift.exists_translation g.regular isCompact_rootCircle (by rintro _ ⟨_, rfl⟩;rfl)
   exact ⟨q, h, e, fun _ => e⟩
 | attach r h ih=>
   choose v s t b using fun i => ih i (a.sub i)
   obtain ⟨p, m, f, g⟩ := r.exists_shift
   have c i : p.AgreeOn (v i) (r.support∩(h i).support) :=
    (a.inter_eq_root i).symm ▸ ((g i).congr (a.root_agrees i)).agreeOn (t i)
   have k i : r.support∩(h i).support ⊆ (h i).seams := (a.inter_eq_root i).symm ▸ (h i).enter_seams
   have j i : r.support∩(h i).support ⊆ r.surface.support := by
      rw[a.inter_eq_root i, (a.root_agrees i).Z_eq];exact (r.surface.exit_subset i.val).trans sdiff_subset
   obtain ⟨q, u, e⟩ :=
     HeightShift.glue_family s (fun i => isCompact_seams _) (fun i => isCompact_support _)
      (by
        rintro i j y ⟨n, w⟩
        by_cases l : i = j
        · subst i; exact n
        exact k j ⟨a.inter_subset_stage l ⟨(h i).seams_in n, w⟩, w⟩)
      (by
        rintro i j y ⟨n, w⟩
        by_cases l : i = j
        · subst i; exact HeightShift.agrees.refl ..
        have f := (h i).seams_in n
        have g := (h j).seams_in w
        have t := a.inter_subset_stage l ⟨f, g⟩
        exact (c i y ⟨t, f⟩).symm.trans (c j y ⟨t, g⟩))
   obtain ⟨l, d, w, z⟩ :=
     m.glue u r.surface.isCompact_support r.isCompact_support
       (isCompact_iUnion fun i => isCompact_seams _)
      (isCompact_iUnion fun i => isCompact_support _)
      (by rintro y ⟨n, w⟩;obtain ⟨i, w⟩ := mem_iUnion.mp w;exact mem_iUnion.mpr ⟨i, k i ⟨r.surface_subset n, w⟩⟩)
      (by rintro y ⟨w, n⟩;obtain ⟨i, w⟩ := mem_iUnion.mp w;exact j i ⟨n, (h i).seams_in w⟩)
      (by
        rintro y ⟨n, w⟩; obtain ⟨i, w⟩ := mem_iUnion.mp w
        exact (c i y ⟨r.surface_subset n, (h i).seams_in w⟩).trans (e i y w).symm)
   refine ⟨l, d, f.replace (w.mono r.surface.root_subset), fun ⟨i, u⟩ => ?_⟩
   exact (b i u).replace (((z.mono (subset_iUnion _ i)).trans (e i)).mono (boundaryAt_seams _ _))

end Grope

end

end OAI.Geometry.DifferentialTopology.Surgery
