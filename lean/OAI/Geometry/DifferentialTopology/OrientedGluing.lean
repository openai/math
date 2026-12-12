import OAI.Geometry.DifferentialTopology.Orientation
import OAI.Geometry.DifferentialTopology.RetractAtlas

/-!
Glue two smooth retracts along a locally invertible relation whose transition maps preserve
orientation.
-/

/-! Oriented gluing of smooth retracts along open subsets. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace Gluing

structure OrientedOverlap (b : Orientation X E) (c : Orientation Y E) (U : Set X) (V : Set Y)
    (r : X → Y → Prop) : Prop where
  shift : ∀ ⦃x y⦄, x ∈ U → y ∈ V → r x y →
       ∃ f : X → Y, RegularAt f x ∧ localSign b c f x = 1 ∧ f x = y ∧ ∀ᶠ u in 𝓝 x, r u (f u)
  gap : ∀ ⦃x y⦄, x ∈ U → y ∈ V → ¬ r x y → ∀ᶠ u in 𝓝 (x, y), ¬ r u.1 u.2

variable {b : Orientation X E} {c : Orientation Y E}
         {U K : Set X} {V L : Set Y} {r : X → Y → Prop}

lemma OrientedOverlap.flip (h : OrientedOverlap b c U V r) :
    OrientedOverlap c b V U (fun y x => r x y) where
 shift {y x} j i u := by
   obtain ⟨f, a, t, d, w⟩ := h.shift i j u
   subst y
   obtain ⟨g, q⟩ := a.smoothInverseAt
   have e := localSign_compWith b c b a q.flip.regularAt
   rw [localSign_congr _ _ q.left, localSign_id, t, one_mul] at e
   refine ⟨g, q.flip.regularAt, e.symm, q.left_apply, ?_⟩
   filter_upwards [q.right, q.smooth_inverse.cont.tendsto.eventually (q.left_apply.symm ▸ w)]
     with y t w
   rwa [show f (g y) = y from t] at w
 gap {y x} i j n :=
    (continuousAt_snd.prodMk_nhds continuousAt_fst).eventually (h.gap j i n)

structure SingleValued (U : Set X) (V : Set Y) (r : X → Y → Prop) : Prop where
 right_unique : ∀ ⦃x y z⦄, x ∈ U → y ∈ V → z ∈ V → r x y → r x z → y = z
 left_unique : ∀ ⦃x y z⦄, x ∈ U → y ∈ V → z ∈ U → r x y → r z y → x = z

variable {H : Type} {s : X → H} {t : Y → H}

/-- A space covered by the two images with the specified overlaps. -/
structure GluedCover (U : Set X) (V : Set Y) (r : X→Y→Prop) (s : X→H) (t : Y→H) : Prop where
 inj_left : InjOn s U
 inj_right : InjOn t V
 cover : univ ⊆ s '' U ∪ t '' V
 eq_iff : ∀ ⦃x y⦄, x ∈ U → y ∈ V → (s x = t y ↔ r x y)

section
omit [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

lemma GluedCover.flip (n : GluedCover U V r s t) :
   GluedCover V U (fun y x => r x y) t s :=
 ⟨n.inj_right, n.inj_left, by rw[union_comm]; exact n.cover, fun _ _ i j => eq_comm.trans (n.eq_iff j i)⟩

lemma exists_gluedCover (u : U.Nonempty) (g : SingleValued U V r) :
   ∃(H : Type)(s : X→H)(t : Y→H), GluedCover U V r s t := by
 let rel : (U ⊕ V) → (U ⊕ V) → Prop
    | .inl x, .inl y => x=y
    | .inr x, .inr y => x=y
    | .inl x, .inr y => r x y
    | .inr y, .inl x => r x y
 have eqv : Equivalence rel := {
   refl i:=by cases i <;> rfl
   symm {i j} h:=by cases i <;> cases j <;> first | exact h| exact Eq.symm h
   trans {i j l} h k := by
      cases i <;> cases j <;> cases l <;> dsimp only [rel] at *
      all_goals try subst_vars
      all_goals first | exact h | exact k | rfl | skip
      · rename_i x y z; exact Subtype.ext (g.left_unique x.prop y.prop z.prop h k)
      · rename_i x y z; exact Subtype.ext (g.right_unique y.prop x.prop z.prop h k)
 }
 let S : Setoid _ := ⟨_, eqv⟩
 classical
 let b := Quotient.mk S (.inl ⟨u.choose, u.choose_spec⟩)
 let f (x : X) := if hx : x ∈ U then Quotient.mk S (.inl ⟨x, hx⟩) else b
 let g (y : Y) := if hy : y ∈ V then Quotient.mk S (.inr ⟨y, hy⟩) else b
 refine ⟨_, f, g, ?_, ?_, ?_, ?_⟩
 · intro x i y j h; simp only [f, dite_eq_left i, dite_eq_left j] at h
   exact congrArg Subtype.val (show (⟨x, i⟩ : U) = ⟨y, j⟩ from Quotient.exact h)
 · intro x i y j h; simp only [g, dite_eq_left i, dite_eq_left j] at h
   exact congrArg Subtype.val (show (⟨x, i⟩ : V) = ⟨y, j⟩ from Quotient.exact h)
 · rintro ⟨x|y⟩ -
   · exact Or.inl ⟨x, x.prop, dite_eq_left _⟩
   · exact Or.inr ⟨y, y.prop, dite_eq_left _⟩
 intro x y i j
 simp only [f, g, dite_eq_left i, dite_eq_left j]
 exact ⟨fun e => Quotient.exact e, fun h => Quotient.sound h⟩

end

def FinalTopology [TopologicalSpace H] (U : Set X) (V : Set Y) (s : X→H) (t : Y→H) :=
  ∀N : Set H, IsOpen N ↔
   ((∀x ∈ U, s x ∈ N → ∀ᶠu in 𝓝 x, s u ∈ N) ∧ (∀y ∈ V, t y ∈ N → ∀ᶠu in 𝓝 y, t u ∈ N))

omit [SmoothRetract X] [SmoothRetract Y] in
lemma exists_finalTopology (U : Set X) (V : Set Y) (s : X→H) (t : Y→H) :
    ∃_h : TopologicalSpace H, FinalTopology (U := U) (V := V) (s := s) (t := t) := by

  refine ⟨{
    IsOpen N := (∀x ∈ U, s x ∈ N → ∀ᶠu in 𝓝 x, s u ∈ N) ∧
        (∀y ∈ V, t y ∈ N → ∀ᶠu in 𝓝 y, t u ∈ N)
    isOpen_univ := by simp
    isOpen_inter := fun _ _ a b => ⟨fun _ i j => (a.1 _ i j.1).and (b.1 _ i j.2),
         fun _ i j => (a.2 _ i j.1).and (b.2 _ i j.2)⟩
    isOpen_sUnion := fun _ o =>
       ⟨fun x i ⟨G, h, t⟩ => ((o _ h).1 x i t).mono fun _ k => ⟨G, h, k⟩,
        fun x i ⟨G, h, t⟩ => ((o _ h).2 x i t).mono fun _ k => ⟨G, h, k⟩⟩
  }, fun _ => Iff.rfl⟩

variable [TopologicalSpace H]

omit [SmoothRetract X] [SmoothRetract Y] in
lemma FinalTopology.flip (h : FinalTopology U V s t) : FinalTopology V U t s :=
   fun N => (h N).trans and_comm

lemma GluedCover.exists_partialHomeomorph [Nonempty X]
   (a : GluedCover U V r s t)(mapp : FinalTopology U V s t)(h : OrientedOverlap b c U V r)
   (o : IsOpen U)(p : IsOpen V) : ∃ e : OpenPartialHomeomorph X H, e.source = U ∧ ⇑e = s := by
 have c:ContinuousOn s U:= fun x i=>ContinuousAt.continuousWithinAt <| show ContinuousAt s x from by
   intro N n
   obtain ⟨W, w, f, j⟩ := _root_.mem_nhds_iff.mp n
   exact (((mapp W).mp f).1 x i j).mono fun z m => w m
 refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (a.inj_left.toPartialEquiv s U) c ?_ o, rfl,
     rfl⟩
 intro S d
 change IsOpen ((s ∘ (Subtype.val : U→X)) '' S)
 erw [image_comp]
 let W := (Subtype.val : U→X) '' S
 have m : IsOpen W := o.isOpenMap_subtype_val _ d
 have l:W⊆U:= by rintro _ ⟨u,_,rfl⟩;exact u.prop
 refine (mapp _).mpr ⟨?_, ?_⟩
 · rintro x i ⟨y, u, e⟩
   exact (m.eventually_mem (a.inj_left (l u) i e ▸ u)).mono fun _ j => mem_image_of_mem _ j
 rintro y i ⟨x, u, e⟩
 obtain ⟨f, j, _, t', r⟩ := h.flip.shift i (l u) ((a.eq_iff (l u) i).mp e)
 filter_upwards [r, j.smoothAt.cont.eventually (m.eventually_mem (t'.symm ▸ u)),
     p.eventually_mem i] with z n k t
 exact ⟨_, k, (a.eq_iff (l k) t).mpr n⟩

end Gluing

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace Gluing

variable {H : Type} [TopologicalSpace H]
         {b : Orientation X E} {c : Orientation Y E}
         {e : OpenPartialHomeomorph X H}
         {p : OpenPartialHomeomorph Y H}
         {r : X → Y → Prop}

variable (h : OrientedOverlap b c e.source p.source r)
         (a : GluedCover e.source p.source r (⇑e) (⇑p))

section

include h a in
private lemma eq_of_overlap {Xv : X} {Yv : Y}
   (i : Xv ∈ e.source)(j : Yv ∈ p.source)
   (u : (𝓝 (e Xv) ⊓ 𝓝 (p Yv)).NeBot) : e Xv = p Yv := by
 let m := 𝓝 (e Xv) ⊓ 𝓝 (p Yv)
 have l : Tendsto (⇑e.symm) m (𝓝 Xv) :=
    (e.left_inv i ▸ (e.symm.continuousAt (e.map_source i)).tendsto).mono_left inf_le_left
 have k : Tendsto (⇑p.symm) m (𝓝 Yv) :=
    (p.left_inv j ▸ (p.symm.continuousAt (p.map_source j)).tendsto).mono_left inf_le_right
 by_contra ne
 have t : ∀ᶠz in m, ¬ r (e.symm z) (p.symm z) := (l.prodMk_nhds k).eventually
    (h.gap i j (mt (a.eq_iff i j).mpr ne))
 obtain ⟨z, o, v, w⟩ :=
   (t.and ((Eventually.filter_mono inf_le_left (e.open_target.eventually_mem (e.map_source i))).and
                   (Eventually.filter_mono inf_le_right (p.open_target.eventually_mem (p.map_source j))))).exists
 exact o ((a.eq_iff (e.map_target v) (p.map_target w)).mp (by rw[e.right_inv v, p.right_inv w]))

omit [SmoothRetract X] in
private lemma eq_of_overlap_same [T2Space X] {x y : X} (i : x ∈ e.source) (j : y ∈ e.source)
   (u : (𝓝 (e x) ⊓ 𝓝 (e y)).NeBot) : e x = e y := by

  apply congrArg (⇑e)
  rw[← e.left_inv i, ←e.left_inv j]
  exact tendsto_nhds_unique (l := (𝓝 (e x) ⊓ 𝓝 (e y)))
    ((e.symm.continuousAt (e.map_source i)).tendsto.mono_left inf_le_left)
    ((e.symm.continuousAt (e.map_source j)).tendsto.mono_left inf_le_right)

include h a in
lemma hausdorff : T2Space H := by
 refine t2_iff_nhds.mpr ?_
 intro x y u
 rcases a.cover (mem_univ x) with ⟨_,i,rfl⟩|⟨_,i,rfl⟩ <;>
    rcases a.cover (mem_univ y) with ⟨_,j,rfl⟩|⟨_,j,rfl⟩
 · exact eq_of_overlap_same i j u
 · exact eq_of_overlap h a i j u
 · exact eq_of_overlap h.flip a.flip i j u
 · exact eq_of_overlap_same i j u

end

include h a
lemma transition {w : H} (m : w ∈ e.target) (n : w ∈ p.target) :
   RegularAt (p.symm∘e) (e.symm w) ∧ localSign b c (p.symm∘e) (e.symm w) = 1 := by
 obtain ⟨f, i, t, j, k⟩ := h.shift (e.map_target m) (p.map_target n)
     ((a.eq_iff (e.map_target m) (p.map_target n)).mp ((e.right_inv m).trans (p.right_inv n).symm))
 have s : p.symm∘e=ᶠ[𝓝 (e.symm w)] f := by
   filter_upwards [e.open_source.eventually_mem (e.map_target m), k,
      i.smoothAt.cont.eventually (p.open_source.eventually_mem (j.symm ▸ p.map_target n))] with z t r o
   rw[comp_apply, (a.eq_iff t o).mpr r, p.left_inv o]
 exact ⟨i.congr s, (localSign_congr _ _ s).trans t⟩

abbrev germ (e : OpenPartialHomeomorph X H) : RetractChart H := ⟨X, e.symm⟩

lemma compatible : (germ e).Compatible (germ p) :=
 fun _ m => (transition h a m.1 m.2).1.smoothAt

lemma exists_smoothRetract [CompactSpace H] :
  ∃_ : SmoothRetract H, RetractChart.IsSmooth (germ e) ∧ RetractChart.IsSmooth (germ p) := by
 have := hausdorff h a
 obtain ⟨g, u⟩ := RetractChart.smoothRetract_of_compatible {germ e, germ p}
    (fun w => by
      rcases a.cover (mem_univ w) with ⟨_,i,rfl⟩|⟨_,i,rfl⟩
      · exact ⟨_, Or.inl rfl, e.map_source i⟩
      · exact ⟨_, Or.inr rfl, p.map_source i⟩)
    (by
      rintro _ (rfl|j) _ (rfl|k)
      · apply RetractChart.compatible_self
      · cases k;exact compatible h a
      · cases j;exact compatible h.flip a.flip
      cases j;cases k;apply RetractChart.compatible_self)
 exact ⟨g, u _ (Or.inl rfl), u _ (Or.inr rfl)⟩

variable [SmoothRetract H]
variable (i : RetractChart.IsSmooth (germ e)) (j : RetractChart.IsSmooth (germ p))

include i in
omit a h in
lemma injectiveRegularOn : InjectiveRegularOn (⇑e) e.source :=
 ⟨fun x m => by
   have v := (i _ (e.map_source m)).flip.regularAt
   change RegularAt (⇑e) (e.symm (e x)) at v
   rwa [e.left_inv m] at v, e.injOn⟩

include i j in
lemma exists_orientation : Nonempty (Orientation H E) := by
 classical
 let P : FrameSigns H E := fun w A =>
    if w ∈ e.target then b.read (e.symm w) (ambientDeriv (⇑e.symm) w ∘L A)
    else c.read (p.symm w) (ambientDeriv (⇑p.symm) w ∘L A)
 refine ⟨Orientation.ofRead P (fun w => ?_)⟩
 by_cases d : w ∈ e.target
 · exact isOrientationAt_of (f := e.symm) (i w d).regularAt b
     ((e.open_target.eventually_mem d).mono fun _ k _ _ _ => ite_eq_left k)
 obtain ⟨x,m,rfl⟩:w∈p '' p.source:=(a.cover (mem_univ w)).resolve_left <| by
    rintro ⟨y, n, l⟩
    exact d (l ▸ e.map_source n)
 refine isOrientationAt_of (f := p.symm) (j _ (p.map_source m)).regularAt c ?_

 filter_upwards [p.open_target.eventually_mem (p.map_source m)] with z y A L v
 by_cases k : z ∈ e.target
 · refine (ite_eq_left k).trans ?_
   obtain ⟨o, u⟩ := transition h a k y
   rw [←read_of_localSign_one o u (v.forward (show RegularAt (⇑e.symm) z from (i _ k).regularAt))]
   rw[comp_apply, e.right_inv k]
   congr 1
   have t : (p.symm∘e)∘e.symm=ᶠ[𝓝 z]p.symm := (e.symm.eventually_left_inverse k).mono
         fun _ q => congrArg p.symm q
   rw [← ContinuousLinearMap.comp_assoc,
        ←ambientDeriv_comp ((i _ k).smoothAt) o.smoothAt,
        ambientDeriv_congr t]
 exact ite_eq_right k

omit a h

/-- Glue oriented charts along a partial bijection near compact subsets. -/
theorem glue_oriented [Nonempty X] [Nonempty Y]
   {U K : Set X}{V L : Set Y}
   (inh : U.Nonempty)
   (o : IsOpen U)(p : IsOpen V)(m : K ⊆ U)(n : L ⊆ V)
   (g : IsCompact K)(l : IsCompact L)
   (loc : OrientedOverlap b c U V r)
   (law : SingleValued U V r)
   (west : ∀x ∈ U, x ∈ K ∨ ∃y ∈ L, r x y)
   (east : ∀y ∈ V, y ∈ L ∨ ∃x ∈ K, r x y) :
   ∃(H : Type)(_t : TopologicalSpace H)(_ : CompactSpace H)(_ : SmoothRetract H)
      (_ : Orientation H E)(s : X→H)(t : Y→H),
      GluedCover U V r s t ∧ InjectiveRegularOn s U ∧ InjectiveRegularOn t V := by
 obtain ⟨Z, s, t, k⟩ := exists_gluedCover inh law
 obtain ⟨_, w⟩ := exists_finalTopology U V s t
 obtain ⟨e, rfl, rfl⟩ := k.exists_partialHomeomorph w loc o p
 obtain ⟨q, rfl, rfl⟩ := k.flip.exists_partialHomeomorph w.flip loc.flip p o

 have d := (g.image_of_continuousOn (e.continuousOn.mono m)).union
       (l.image_of_continuousOn (q.continuousOn.mono n))
 have f : e '' K ∪ q '' L = univ := univ_subset_iff.mp fun z _ => by
   rcases k.cover (mem_univ z) with ⟨x,i,rfl⟩|⟨y,j,rfl⟩
   · rcases west _ i with t|⟨_,u,v⟩
     · exact Or.inl (mem_image_of_mem _ t)
     exact Or.inr ⟨_, u, ((k.eq_iff i (n u)).mpr v).symm⟩
   rcases east _ j with t|⟨_,u,v⟩
   · exact Or.inr (mem_image_of_mem _ t)
   exact Or.inl ⟨_, u, (k.eq_iff (m u) j).mpr v⟩
 have := isCompact_univ_iff.mp (f ▸ d)
 obtain ⟨d', u, v⟩ := exists_smoothRetract loc k
 obtain ⟨b'⟩ := exists_orientation loc k u v
 exact ⟨Z, _, this, d', b', _, _, k, injectiveRegularOn u, injectiveRegularOn v⟩

end Gluing

end

end OAI.Geometry.DifferentialTopology
