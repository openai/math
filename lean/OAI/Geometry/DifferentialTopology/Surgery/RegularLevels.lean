import OAI.Geometry.DifferentialTopology.Surgery.LevelShifts

/-!
Trivialize a band of regular levels of a proper Morse function and compose level traces along
successive intervals.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

section
variable {K : Set X} [SmoothRetract ↥K]
 {g : Y → K} {y : Y}

/-- Detect smoothness with immersed subtype. -/
lemma smoothAt_subtype
   (i : ImmersionAt (Subtype.val : K → X) (g y))
   (h : SmoothAt (Subtype.val ∘ g) y) :
 SmoothAt g y := by
 obtain ⟨p, q⟩ := i.smoothLeftInverseAt
 refine (h.compWith q.smooth_inverse).congr ?_
 exact (q.left.comp_tendsto ((IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr h.cont.tendsto)
   : Tendsto g _ _)).symm

lemma immersionAt_subtype (i : ImmersionAt (Subtype.val : K → X) (g y))
    (h : ImmersionAt (Subtype.val ∘ g) y) :
    ImmersionAt g y :=
 let d := smoothAt_subtype i h.smoothAt
 ⟨d, fun v m e => h.injectiveDeriv _ m (by rw [d_comp d i.smoothAt, e, map_zero])⟩

end

open Classical in
lemma induced_smoothRetract {K : Set X} {p : X → X}
    (a : ∀ x ∈ K, SmoothAt p x) (r : ∀ x ∈ K, p x = x)
    (m : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, p z ∈ K) :
    ∃ _ : SmoothRetract ↥K, ∀ x : K, ImmersionAt Subtype.val x := by
 let w (h : Nonempty K) (z : X) : K :=
    if i : p z ∈ K then ⟨_, i⟩ else h.some
 have u (h : Nonempty K) (x : K) : w h x.val = x := by
    have j := r x.val x.prop
    simp [w, j]
 let g : SmoothRetract ↥K :=
   { Ambient := Ambient X, embed := embed ∘ Subtype.val
     retract := fun [h : Nonempty K] => w h ∘ retract (h := h.map Subtype.val)
     isEmbedding := SmoothRetract.isEmbedding.comp IsEmbedding.subtypeVal
     retract_embed := fun _ => by simp [u]
     smooth_retraction := fun x => by
       have : Nonempty X := ⟨x.val⟩
       have s := ((SmoothAt.retract x.val).compWith (by rw [SmoothRetract.retract_embed]; exact a _ x.prop)).compWith (SmoothAt.embed _)
       refine smoothAt_euclidean_iff.mp (s.congr ?_)
       filter_upwards [(tendsto_retract x.val).eventually (m _ x.prop)] with z e
       simp [w, e] }

 use g
 intro x
 let := g
 have : Nonempty K := ⟨x⟩
 have h : SmoothLeftInverseAt Subtype.val (retract (X:=↥K) ∘ embed (X := X)) x :=
   ⟨SmoothAt.of_embed_comp (SmoothAt.embed x),
     (SmoothAt.embed x.val).compWith (SmoothAt.retract x),
     .of_eq (funext fun y => SmoothRetract.retract_embed y)⟩
 exact h.immersionAt

class ProperMorseFunction (f : X → ℝ) : Prop where
  morse : MorseFunction f
  compact_sublevel : CompactSublevels f
  dim : HasDimension X 5

class RegularLevel (f : X → ℝ) (s : ℝ) : Prop where
  regular : IsRegularValue f s

variable {f : X → ℝ} {s t : ℝ} [h : ProperMorseFunction f]

lemma levelSet_compact (f : X → ℝ) (s : ℝ) [p : ProperMorseFunction f] :
    IsCompact (levelSet f s) :=
  (p.compact_sublevel s).of_isClosed_subset (isClosed_eq p.morse.cont continuous_const)
      (fun _ x => (show _ = _ from x).le)

lemma levelBand_compact (f : X → ℝ) (s t : ℝ) [p : ProperMorseFunction f] :
     IsCompact (levelBand f s t) :=
  (p.compact_sublevel t).of_isClosed_subset (isClosed_Icc.preimage p.morse.cont)
      (fun _ x => x.2)

namespace Levels
scoped instance (f : X → ℝ) (s : ℝ) [ProperMorseFunction f] : CompactSpace (levelSet f s) :=
  isCompact_iff_compactSpace.mp (levelSet_compact _ _)
scoped instance (f : X → ℝ) (s t : ℝ) [ProperMorseFunction f] : CompactSpace (levelBand f s t) :=
  isCompact_iff_compactSpace.mp (levelBand_compact _ _ _)
end Levels

open scoped Levels

variable [q : RegularLevel f s]

lemma immersionAt_levelInclusion :
    ∃ _ : SmoothRetract ↥(levelSet f s), ∀ x : levelSet f s, ImmersionAt Subtype.val x := by
 obtain ⟨u, p⟩ := exists_levelShift h.morse.smoothAt (levelSet_compact f s)
         fun x m => q.regular x m
 let j (x) := (s - f x, x)
 have b (x) (m : x ∈ levelSet f s) : j x = (0, x) := by
   simp [j, show f x = s from m]
 have a (x) : SmoothAt j x := by unfold j; have := h.morse.smoothAt x; fun_prop
 apply induced_smoothRetract (p := u ∘ j)
 · exact fun x m => (a x).compWith ((b x m).symm ▸ (p x m).smoothAt)
 · exact fun x m => (congr_arg _ (b x m)).trans (p x m).initial.eq_of_nhds
 · intro x m
   filter_upwards [(a x).cont.eventually
       ((b x m).symm ▸ (p x m).shifts : f ∘ u =ᶠ[𝓝 _] _)] with y i
   exact i.trans (sub_add_cancel s (f y))

namespace Levels
scoped instance : SmoothRetract ↥(levelSet f s) := immersionAt_levelInclusion.choose
end Levels

lemma levelSet_immersionAt (x : levelSet f s) : ImmersionAt Subtype.val x :=
 immersionAt_levelInclusion.choose_spec x

open Classical in
def projectToSet (K : Set X) [d : Nonempty K] (x : X) : K :=
   if p : x ∈ K then ⟨x, p⟩ else d.some

omit [TopologicalSpace X] [SmoothRetract X] in
@[simp] lemma projectToSet_coe {K : Set X} [Nonempty K] (x : K) :
   projectToSet K x.val = x := dite_eq_left x.prop

omit [TopologicalSpace X] [SmoothRetract X] in
lemma projectToSet_of_mem {K : Set X} [Nonempty K] {x : X} (d : x ∈ K) :
    (projectToSet K x).val = x := congr_arg Subtype.val (dite_eq_left d)

open Classical in
lemma levelSet_localDim (x : levelSet f s) {l : X → Y}
   (p : DifferentialTopology.RegularAt (fun u => (f u, l u)) x.val) :
   localDim x = localDim (l x.val) := by
 have : Nonempty (levelSet f s) := ⟨x⟩
 obtain ⟨r, b⟩ := p.smoothInverseAt
 let j y := projectToSet (levelSet f s) (r (s, y))
 have e : (f x.val, l x.val) = (s, l x.val) := Prod.ext x.prop rfl
 have v : Tendsto (fun y => (s, y)) (𝓝 (l x.val)) (𝓝 (f x.val, l x.val)) :=
     e.symm ▸ continuousAt_const.tendsto.prodMk_nhds continuousAt_id
 have i := v.eventually b.right
 have z : Subtype.val ∘ j =ᶠ[𝓝 (l x.val)] fun y => r (s, y) :=
     i.mono fun y w => projectToSet_of_mem (congr_arg Prod.fst w)
 have a : SmoothInverseAt (l ∘ Subtype.val) j x :=
   { smoothAt := (levelSet_immersionAt x).smoothAt.compWith (p.smoothAt.compWith (SmoothAt.snd _))
     smooth_inverse := smoothAt_subtype (levelSet_immersionAt _) ((SmoothAt.right (e ▸ b.smooth_inverse)).congr z)
     left := by
       filter_upwards [continuous_subtype_val.continuousAt.eventually b.left] with y w
       have d : (s, l y.val) = (f y.val, l y.val) := Prod.ext y.prop.symm rfl
       exact (congr_arg _ ((congr_arg r d).trans (show _ = y.val from w))).trans
         (projectToSet_coe (K := levelSet f s) y)
     right := z.and i |>.mono fun _ w =>
         (congr_arg l w.1).trans (congr_arg Prod.snd w.2) }
 exact a.regularAt.dim_eq

lemma levelSet_hasDimension : HasDimension ↥(levelSet f s) 4 := by
 intro x
 obtain ⟨l, p⟩ := (q.regular _ x.prop).exists_kernel_chart (h.morse.smoothAt _)
 have a := p.dim_eq
 rw [h.dim _, localDim_split, localDim_low, finrank_self] at a
 rw [levelSet_localDim x p]; exact Nat.add_left_cancel (n := 1) a.symm

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
open scoped Levels
variable {a b c d : ℝ} {f : X → ℝ}

omit [TopologicalSpace X] [SmoothRetract X] in
lemma lower_subset_levelBand (f : X → ℝ) (r : a ≤ b) : levelSet f a ⊆ levelBand f a b :=
  fun _ h => mem_ofPred.mpr ⟨(mem_ofPred.mp h).ge, (mem_ofPred.mp h).le.trans r⟩

omit [TopologicalSpace X] [SmoothRetract X] in
lemma upper_subset_levelBand (f : X → ℝ) (r : a ≤ b) : levelSet f b ⊆ levelBand f a b :=
  fun _ h => mem_ofPred.mpr ⟨r.trans (mem_ofPred.mp h).ge, (mem_ofPred.mp h).le⟩

abbrev lowerLevelInclusion (f : X → ℝ) (r : a ≤ b) := inclusion (lower_subset_levelBand f r)

abbrev upperLevelInclusion (f : X → ℝ) (r : a ≤ b) := inclusion (upper_subset_levelBand f r)

omit [SmoothRetract X] in
lemma ContinuousInjection.sub {K L : Set X} (s : K ⊆ L) : ContinuousInjection (inclusion s) :=
   (ContinuousInjection.subtype _).codRestrict _

def levelTrace (f : X → ℝ) [ProperMorseFunction f] (r : a ≤ b) :
    CospanClass (levelSet f a) (levelSet f b) :=
  (ContinuousInjection.sub (lower_subset_levelBand f r)).classOf (ContinuousInjection.sub
      (upper_subset_levelBand f r))

omit [TopologicalSpace X] [SmoothRetract X] in
private lemma levelBand_subset_left (f : X → ℝ) (a : ℝ) (v : b ≤ c) :
    levelBand f a b ⊆ levelBand f a c :=
 fun _ w => ⟨w.1, w.2.trans v⟩

omit [TopologicalSpace X] [SmoothRetract X] in
private lemma levelBand_subset_right (f : X → ℝ) (r : a ≤ b) (c : ℝ) :
    levelBand f b c ⊆ levelBand f a c :=
 fun _ w => ⟨r.trans w.1, w.2⟩

omit [SmoothRetract X] in
private lemma levelTrace_pushoutDiagram (f : X → ℝ) (r : a ≤ b) (s : b ≤ c) :
    PushoutDiagram (upperLevelInclusion f r) (lowerLevelInclusion f s)
     (inclusion (levelBand_subset_left f a s)) (inclusion (levelBand_subset_right f r c)) := by
 refine ⟨⟨ContinuousInjection.sub _, ContinuousInjection.sub _, ?_⟩, ContinuousInjection.sub _,
     ContinuousInjection.sub _, ?_⟩
 · intro x y
   constructor
   · intro i
     have u : x.val = y.val := congr_arg Subtype.val i
     exact ⟨⟨x.val, le_antisymm x.prop.2 (u.symm ▸ y.prop.1)⟩, rfl, Subtype.ext u⟩
   · rintro ⟨_, rfl, rfl⟩; rfl

 intro z
 rcases le_total (f z.val) b with h|h
 · exact Or.inl ⟨⟨_, z.prop.1, h⟩, rfl⟩
 exact Or.inr ⟨⟨_, h, z.prop.2⟩, rfl⟩

lemma levelTrace_comp (f : X → ℝ) [ProperMorseFunction f] (r : a ≤ b) (s : b ≤ c) :
    levelTrace f r •• levelTrace f s = levelTrace f (r.trans s) := by
 unfold levelTrace
 rw [comp_classOf (levelTrace_pushoutDiagram f r s) (ContinuousInjection.sub _)
     (ContinuousInjection.sub _) (ContinuousInjection.sub _) (ContinuousInjection.sub _)]

def HasOrderedTrace (f : X → ℝ) [ProperMorseFunction f] (a b : ℝ) :=
 ∀ (_ : RegularLevel f a) (_ : RegularLevel f b), Nonempty (levelSet f a) →
   Nonempty (levelSet f b) → ∀ r : a < b, IndexOrdered (levelTrace f r.le)

variable [p : ProperMorseFunction f] [RegularLevel f a] [RegularLevel f b]

lemma sorted_levelTrace
    (l : a < b)
    (v : ∀ s ∈ Icc a b, Nonempty (levelSet f s))
    (near : ∀ e ∈ Icc a b, IsRegularValue f e →
         ∀ᶠ z in 𝓝 (e, e), HasOrderedTrace f z.1 z.2)
    (about : ∀ e ∈ Icc a b, ∀ᶠ t in 𝓝 (0 : ℝ), HasOrderedTrace f (e-t) (e+t)) :
 IndexOrdered (levelTrace f l.le) := by
 have : Nonempty (levelSet f a) := v a (left_mem_Icc.mpr l.le)
 let S := {s ∈ Icc a b | ∃ _ : RegularLevel f s, a = s ∨ ∃ r : a ≤ s, IndexOrdered (levelTrace f r)}
 have n : a ∈ S := ⟨left_mem_Icc.mpr l.le, inferInstance, Or.inl rfl⟩
 have z : S.Nonempty := ⟨_, n⟩
 have u : b ∈ upperBounds S := fun _ h => h.1.2
 have w : BddAbove S := ⟨b, u⟩
 let e := sSup S
 have ie : e ∈ Icc a b := ⟨le_csSup w n, csSup_le z fun _ d => d.1.2⟩
 have advance : ∀ s ∈ S, ∀ t ≤ b, RegularLevel f t → HasOrderedTrace f s t → s ≤ t → t ∈ S := by
    intro s m t tb h i st
    rcases st.eq_or_lt with rfl|g
    · exact m
    obtain ⟨j, k⟩ := m.2
    have : Nonempty (levelSet f s) := v s m.1
    have d := i j h inferInstance (v t ⟨m.1.1.trans st, tb⟩) g
    refine ⟨⟨m.1.1.trans st, tb⟩, h, Or.inr ⟨m.1.1.trans st, ?_⟩⟩
    rcases k with h'|⟨r,p⟩
    · subst s; exact d
    rw [← levelTrace_comp f r st]
    exact p.chain d levelSet_hasDimension
 have thick : ∃ᶠ s in 𝓝 e, s ∈ S := by
    rw [frequently_iff]
    intro T m
    obtain ⟨d, h, i⟩ := Metric.mem_nhds_iff.mp m
    obtain ⟨s, k, q⟩ := exists_lt_of_lt_csSup z (sub_lt_self e h)
    have g : s ≤ e := le_csSup w k
    exact ⟨s, i (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith), k⟩
 rcases ie.2.eq_or_lt with eB|eB
 · have m : b ∈ Icc a b := eB ▸ ie
   obtain ⟨s, i, p⟩ := (thick.and_eventually
      ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
       (near e ie (eB.symm ▸ RegularLevel.regular)))).exists
   have h := advance s i b le_rfl inferInstance (by rw [←eB]; exact p) (u i)
   exact (h.2.choose_spec.resolve_left l.ne).choose_spec

 exfalso
 have void {t} (r : e < t) : t ∉ S := fun m => r.not_ge (le_csSup w m)
 have i : ∀ᶠ t in 𝓝 e, e < t → t ≤ b ∧ RegularLevel f t :=
   ((gt_mem_nhds eB).and (p.morse.regular_near e)).mono fun _ q r =>
     ⟨q.1.le, ⟨q.2 r.ne'⟩⟩
 by_cases g : e ∈ S
 · obtain ⟨t, r, k, a⟩ := ((frequently_gt_nhds e).and_eventually (i.and
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
       (near e ie g.2.choose.regular)))).exists
   exact void r (advance _ g t (k r).1 (k r).2 a r.le)
 have t : Tendsto (fun s => e-s) (𝓝 e) (𝓝 0) := sub_self e ▸ tendsto_const_nhds.sub tendsto_id
 obtain ⟨s, m, j, k⟩ := (thick.and_eventually ((t.eventually (about e ie)).and
     (((show
       Tendsto (fun s => e + (e - s)) (𝓝 e) (𝓝 e) by simpa using t.const_add e)).eventually i))).exists
 have q : s < e := lt_of_le_of_ne (le_csSup w m) fun p => g (p ▸ m)
 have r : e < e + (e-s) := by linarith
 simp only [sub_sub_cancel] at j
 exact void r (advance _ m _ (k r).1 (k r).2 j (by linarith))

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Trivialization over short intervals, also for a closed moving exterior. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {f : X → ℝ} {E : Set X} {I : Set ℝ} {u v : ℝ × X → X} {a b c d : ℝ}

def initialSlice (E : Set X) (f : X → ℝ) (a : ℝ) := E ∩ levelSet f a

abbrev timeSlice (u : ℝ × X → X) (t : ℝ) := fun x => u (t, x)

structure LevelTrivialization (f : X → ℝ) (E : Set X) (u : ℝ × X → X)
    (a : ℝ) (I : Set ℝ) : Prop where
 closed : IsClosed E
 ordConnected : I.OrdConnected
 smoothAt : ∀ t ∈ I, ∀ x ∈ initialSlice E f a, SmoothAt u (t, x)
 initial : EqOn (timeSlice u a) id (initialSlice E f a)
 bijOn {t} : t ∈ I → BijOn (timeSlice u t) (initialSlice E f a) (initialSlice E f t)
 regularAt {t x} : t ∈ I → x ∈ initialSlice E f a → DifferentialTopology.RegularAt (timeSlice u t) x
 shifts_level {t x} : t ∈ I → x ∈ initialSlice E f a →
    f ∘ (timeSlice u t) =ᶠ[𝓝 x] fun y => t - a + f y

variable [l : ProperMorseFunction f]

lemma initialSlice_compact (p : IsClosed E) (a) : IsCompact (initialSlice E f a) :=
 (levelSet_compact f a).inter_left p

abbrev shift (a : ℝ) (u : ℝ × X → X) := fun z : ℝ × X => u (z.1-a, z.2)

theorem exists_levelTrivialization (p : IsClosed E)
   (s : ∀ x ∈ initialSlice E f c, LevelShiftAt f v x)
   (j : ∀ x ∈ initialSlice E f c, ∀ᶠ z in 𝓝 (0, x), z.2 ∈ E ↔ v z ∈ E) :
 ∃ I ∈ 𝓝 c, LevelTrivialization f E (shift c v) c I := by
 let H := initialSlice E f c
 let u := shift c v
 have k : IsCompact H := initialSlice_compact p _
 have covers : ∀ᶠ d in 𝓝 c, SurjOn (timeSlice u d) H (initialSlice E f d) := by
    let K := E ∩ sublevelSet f (c+1)
    have i : IsCompact K := (l.compact_sublevel (c+1)).inter_left p
    have h :=
      OAI.Topology.Compactness.eventually_forall_fiber i l.morse.cont.continuousOn (y := c)
      (p := fun y => y ∈ timeSlice u (f y) '' H) (by
        intro x m e
        have nx : x ∈ H := ⟨m.1, e⟩
        have q := s x nx
        have w := q.regular_track.image_mem_nhds (q.shifts.and (j x nx))
        have ee : track v (0, x) = (f x - c, x) :=
          Prod.ext (sub_eq_zero.mpr e).symm q.initial.eq_of_nhds
        rw [ee] at w
        filter_upwards [(((l.morse.cont.continuousAt.sub continuousAt_const).prodMk
           continuousAt_id).eventually w).filter_mono nhdsWithin_le_nhds,
           self_mem_nhdsWithin] with y a b
        obtain ⟨z, ⟨e, i⟩, r⟩ := a
        change (z.1, v z) = (f y - c, y) at r
        obtain ⟨t, u⟩ := Prod.mk.inj r
        change f (v z) = _ at e
        exact ⟨z.2, ⟨i.mpr (u.symm ▸ b.1), show f z.2 = c from by
              rw [t,u] at e; linarith⟩,by rw [show timeSlice _ _ _ = v (f y - c,z.2) from rfl,←t]; exact u⟩)
    filter_upwards [h, Iio_mem_nhds (show c < c+1 by simp)] with t a g
    rintro y ⟨m, e⟩
    have q : f y = t := e
    exact q ▸ a _ ⟨m, q.le.trans (le_of_lt g)⟩ e

 obtain ⟨U, o, h, w⟩ :=
   (levelShiftAt_injectiveRegularOn s).exists_open_extension (isCompact_singleton.prod k)
 have d :=
   OAI.Topology.Compactness.eventually_forall_of_prod_nhds k (y := (0 : ℝ))
     (q := fun t y => (t, y) ∈ U ∧
    f ∘ v =ᶠ[𝓝 (t, y)] (fun z => z.1 + f z.2) ∧ (y ∈ E ↔ v (t, y) ∈ E))
    fun x m => (o.eventually_mem (show ((0 : ℝ), x) ∈ U from h ⟨rfl, m⟩)).and
      ((eventually_eventuallyEq_nhds.mpr (s x m).shifts).and (j x m))
 have T : Tendsto (fun d => d-c) (𝓝 c) (𝓝 0) := by simpa using (tendsto_id (x:=𝓝 c)).sub_const c
 obtain ⟨a, b, q, ab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (covers.and (T.eventually d))
 have i (t) (m : t ∈ Ioo a b) (x) (n : x ∈ H) := (ab m).2 x n
 refine ⟨_, isOpen_Ioo.mem_nhds q,
    ⟨p, ordConnected_Ioo, fun t m x n => ?_, ?_, ?_, ?_, ?_⟩⟩
 · exact (((SmoothAt.fst _).sub (.away _ c)).mk (.snd _)).compWith
       (g := v) ((w.smoothAt _ (i t m x n).1).compWith (.snd _))
 · exact fun x n => by simp [timeSlice,shift,(s x n).initial.eq_of_nhds]
 · intro t m
   refine ⟨fun x n => ⟨(i t m x n).2.2.mp n.1, ?_⟩, fun x n y q e =>
         congr_arg Prod.snd (w.inj (i t m x n).1 (i t m y q).1 (Prod.ext rfl e)), (ab m).1⟩
   exact (i t m x n).2.1.eq_of_nhds.trans (by simp [show f x = c from n.2])
 · exact fun {t x} m n => (w.regularAt _ (i _ m _ n).1).ofTrack
 exact fun {t x} m n => (i _ m _ n).2.1.comp_tendsto (continuousAt_const.prodMk continuousAt_id)

theorem LevelTrivialization.exists_motion [Nonempty X] (h : LevelTrivialization f E u c I)
    (g : a ∈ I) :
 ∃ v, LevelTrivialization f E v a I ∧
    ∀ t, ∀ x ∈ initialSlice E f c, v (t, u (a, x)) = u (t, x) := by
 have p : InjectiveRegularOn (timeSlice u a) (initialSlice E f c) :=
    ⟨fun _ m => h.regularAt g m, (h.bijOn g).injOn⟩
 obtain ⟨r, b⟩ := p.toInjectiveImmersionOn.smoothLeftInverseAt (initialSlice_compact h.closed c)
 have q (x) (m : x ∈ initialSlice E f c) :=
    (b x m).partner (p.regularAt _ m).dim_eq
 have z {x} (m : x ∈ initialSlice E f a) :
     r x ∈ initialSlice E f c ∧ SmoothInverseAt r (timeSlice u a) x := by
    obtain ⟨x, n, rfl⟩ := (h.bijOn g).surjOn m
    exact ⟨(q x n).left_apply.symm ▸ n, (q x n).flip⟩
 refine ⟨fun w => u (w.1, r w.2), ⟨h.closed, h.ordConnected, fun t i x m =>
     ((SmoothAt.fst _).mk ((z m).2.regularAt.smoothAt.comp (.snd _))).compWith (h.smoothAt _ i _ (z m).1),
     fun x m => (z m).2.left_apply,
     fun i => (h.bijOn i).comp (BijOn.symm ⟨fun _ m => (z m).2.left_apply, fun _ m => (q _ m).left_apply⟩ (h.bijOn g)),
     fun {t x} i m => (z m).2.regularAt.compWith (h.regularAt i (z m).1), ?_⟩,
     fun t x m => by simp only [show r (u (a,x)) = x from (q _ m).left_apply]⟩
 intro t x i m
 filter_upwards [(z m).2.smoothAt.cont.eventually
    ((h.shifts_level i (z m).1).and (h.shifts_level g (z m).1)), (z m).2.left] with y h e
 exact h.1.trans (by
     have k := h.2
     rw [comp_apply, show timeSlice u a _ = y from e] at k
     linarith)

def levelSlice (E : Set X) (f : X → ℝ) (t : ℝ) := (Subtype.val : levelSet f t → X) ⁻¹' E

variable [dB : Nonempty (levelSet f b)]

def sliceEnd (f : X → ℝ) (u : ℝ × X → X) (a b : ℝ)
    [Nonempty (levelSet f b)] (x : levelSet f a) : levelSet f b :=
 projectToSet _ (timeSlice u b x.val)

omit l in
lemma LevelTrivialization.end_eq (p : LevelTrivialization f E u a I) (i : b ∈ I) {x : levelSet f a}
     (m : x ∈ levelSlice E f a) :
    (sliceEnd f u a b x).val = timeSlice u b x.val :=
  projectToSet_of_mem ((p.bijOn i).mapsTo (show x.val ∈ initialSlice _ _ _ from ⟨m, x.prop⟩)).2

omit l in
lemma LevelTrivialization.end_bij (p : LevelTrivialization f E u a I) (i : b ∈ I) :
   BijOn (sliceEnd f u a b) (levelSlice E f a) (levelSlice E f b) := by

 refine ⟨fun x m => ?_, fun x m y n q => Subtype.ext ((p.bijOn i).injOn ⟨m, x.prop⟩ ⟨n, y.prop⟩
         ((p.end_eq i m).symm.trans ((congr_arg Subtype.val q).trans (p.end_eq i n)))), ?_⟩
 · exact (show _ ∈ E by rw [p.end_eq i m]; exact ((p.bijOn i).mapsTo ⟨m, x.prop⟩).1)
 intro y n
 obtain ⟨x, m, e⟩ := (p.bijOn i).surjOn (show y.val ∈ _ from ⟨n, y.prop⟩)
 exact ⟨⟨x, m.2⟩, m.1, Subtype.ext ((p.end_eq i (x := ⟨x, m.2⟩) m.1).trans e)⟩

open scoped Levels

lemma LevelTrivialization.end_injectiveRegularOn [RegularLevel f a] [RegularLevel f b]
    (p : LevelTrivialization f E u a I) (i : b ∈ I) :
   InjectiveRegularOn (sliceEnd f u a b) (levelSlice E f a) := by
 refine ⟨fun x m => ImmersionAt.regular_of_dim (immersionAt_subtype (levelSet_immersionAt _)
     (((levelSet_immersionAt x).compWith (p.regularAt i ⟨m, x.prop⟩).toImmersionAt).congr ?_))
      ((levelSet_hasDimension x).trans (levelSet_hasDimension _).symm), (p.end_bij i).injOn⟩
 filter_upwards [continuous_subtype_val.continuousAt.eventually
        (p.shifts_level i (show x.val ∈ initialSlice E f a from ⟨m, x.prop⟩))] with y e
 have eq : f (timeSlice u b y.val) = b :=
     e.trans (by rw [show f y.val = a from y.prop]; simp)
 exact projectToSet_of_mem eq

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
open scoped Levels

variable {f : X → ℝ} {E : Set X} {I : Set ℝ} {u v : ℝ × X → X} {a b c d : ℝ}

def affineTime (a b : ℝ) (t : Time) := a + t.val * (b - a)

@[simp] lemma affineTime_left (a b) : affineTime a b 0 = a := by simp [affineTime]

@[simp] lemma affineTime_right (a b) : affineTime a b 1 = b := by simp [affineTime]

lemma affineTime_cont (a b) : Continuous (affineTime a b) := by unfold affineTime;fun_prop

lemma affineTime_inj (l : a < b) : Injective (affineTime a b) := fun _ _ e =>
  Subtype.ext ((mul_right_cancel₀ (sub_ne_zero.mpr l.ne') (add_left_cancel e)))

lemma affineTime_mem (l : a ≤ b) (t : Time) : affineTime a b t ∈ Icc a b := by
 have h : 0 ≤ t.val ∧ t.val ≤ 1 := t.prop
 constructor <;> unfold affineTime <;> nlinarith

lemma affineTime_onto (l : a < b) {r} (h : r ∈ Icc a b) : r ∈ range (affineTime a b) :=
 have m : (r-a)/(b-a) ∈ unitInterval :=
    ⟨div_nonneg (by linarith [h.1]) (by linarith),
     (div_le_one (by linarith)).mpr (by linarith [h.2])⟩
 ⟨⟨_, m⟩, show a+_/_*_ = _ from by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr l.ne')]; abel⟩

theorem LevelTrivialization.reparametrize {Z : Type} [TopologicalSpace Z] {d : Z → levelSet f a}
   (p : ContinuousInjection d) (q : range d = levelSlice E f a)
   (h : LevelTrivialization f E u a I) (l : a < b) (i : a ∈ I) (j : b ∈ I) :
   ∃ e : Z × Time → levelBand f a b, ContinuousInjection e ∧
      range e = (Subtype.val : levelBand f a b → X) ⁻¹' E ∧
      ∀ z t, (e (z, t)).val = u (affineTime a b t, (d z).val) := by
 have m (t) := h.ordConnected.out i j (affineTime_mem l.le t)
 have r (z) : (d z).val ∈ initialSlice E f a :=
    ⟨show d z ∈ levelSlice E f a by rw [← q]; exact mem_range_self _, (d z).prop⟩
 have s z t := (h.bijOn (m t)).mapsTo (r z)
 have b1 z t : f (u (affineTime a b t, _)) = _ := (s z t).2
 let e (x : Z × Time) : levelBand f a b :=
  ⟨u (_, (d x.1).val),
   (show f (u (affineTime a b x.2,_)) ∈ _ by rw [b1]; exact affineTime_mem l.le _)⟩
 refine ⟨e, ⟨?_, ?_⟩, subset_antisymm ?_ ?_, fun _ _ => rfl⟩
 · refine IsEmbedding.subtypeVal.continuous_iff.mpr (continuous_iff_continuousAt.mpr fun x =>
       ContinuousAt.comp (f := fun w : Z × Time => (affineTime a b w.2, (d w.1).val))
          (h.smoothAt _ (m x.2) _ (r x.1)).cont ?_)
   have := affineTime_cont a b; have := p.continuous; fun_prop
 · rintro ⟨x, t⟩ ⟨y, t'⟩ n
   have eq : u (_, _) = _ := congr_arg Subtype.val n
   simp only [e] at eq
   have g := congr_arg f eq
   rw [b1, b1] at g
   obtain rfl := affineTime_inj l g
   exact Prod.ext (p.inj (Subtype.ext ((h.bijOn (m t)).injOn (r x) (r y) eq))) rfl
 · rintro _ ⟨x, rfl⟩; exact (s _ _).1
 · intro x k
   obtain ⟨t, w⟩ := affineTime_onto l (show f x.val ∈ _ from x.prop)
   obtain ⟨y, m, n⟩ := (h.bijOn (m t)).surjOn (show x.val ∈ _ from ⟨k, w.symm⟩)
   obtain ⟨z, o⟩ := q.symm.subset (show (⟨y, m.2⟩ : levelSet f a) ∈ levelSlice E f a from m.1)
   exact ⟨(z, t), Subtype.ext ((congr_arg _ (congr_arg Subtype.val o)).trans n)⟩

variable [p : ProperMorseFunction f]

lemma LevelTrivialization.ordered_trace (h : LevelTrivialization f univ u a I) (i : a ∈ I)
    (j : b ∈ I) :
    HasOrderedTrace f a b := by
 intro ha hb na nb l
 have s : IsDiffeomorphism (sliceEnd f u a b) :=
   ⟨fun x => (h.end_injectiveRegularOn j).regularAt x trivial, bijOn_univ.mp (h.end_bij j)⟩
 let w := s.homeomorph
 have g : (graphClass w).withCylinder = levelTrace f l.le := by
    obtain ⟨r, k, m, e⟩ := h.reparametrize (ContinuousInjection.id ↥(levelSet f a))
       (by rw [range_id]; rfl) l i j
    obtain ⟨d, t⟩ := k.exists_homeomorph (range_eq_univ.symm.mpr m)
    unfold CospanClass.withCylinder cyl levelTrace
    rw [graphClass_right]
    refine classOf_eq_iff.mpr ⟨d, fun x => ?_, fun y => ?_⟩
    · exact Subtype.ext (by rw [show d _ = _ from congrFun t _,cylinderInclusion,e,affineTime_left]
                            exact h.initial (show (id x).val ∈ _ from ⟨trivial, x.prop⟩))
    · have c : y.val = u (b, (w.symm y).val) :=
       (congr_arg Subtype.val (w.apply_symm_apply y).symm).trans
       (h.end_eq j (show w.symm y ∈ _ from trivial))
      exact Subtype.ext (by rw [show d _ = _ from congrFun t _, comp_apply,cylinderInclusion,e,affineTime_right]
                            exact c.symm)

 rw [← g]
 exact (IndexTrace.of_diffeomorphism (show IsDiffeomorphism ⇑w from s) 1).indexOrdered
   (by decide) levelSet_hasDimension

theorem hasOrderedTrace_regular (q : IsRegularValue f c) :
   ∀ᶠ z in 𝓝 (c, c), HasOrderedTrace f z.1 z.2 := by
 obtain ⟨v, a⟩ := exists_levelShift p.morse.smoothAt (levelSet_compact f c) q
 obtain ⟨I, n, h⟩ := exists_levelTrivialization isClosed_univ
      (f := f) (c := c) (v := v)
      (fun _ m => a _ m.2) (fun _ _ => .of_forall fun _ => Iff.rfl)
 filter_upwards [continuousAt_fst.eventually n, continuousAt_snd.eventually n] with z l r
 by_cases j : Nonempty X
 · obtain ⟨_, g, _⟩ := h.exists_motion l
   exact g.ordered_trace l r
 intro _ _ na
 exact (j (na.map Subtype.val)).elim

end

end OAI.Geometry.DifferentialTopology.Surgery
