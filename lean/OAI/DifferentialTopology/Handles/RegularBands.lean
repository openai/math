module

public import OAI.DifferentialTopology.Handles.LevelIntervals

namespace OAI

@[expose] public section

/-! Trivialization over short intervals, also for a closed moving exterior. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {f : X → ℝ} {E : Set X} {I : Set ℝ} {u v : ℝ × X → X} {a b c d : ℝ}

def restrictedLevel (E : Set X) (f : X → ℝ) (a : ℝ) := E ∩ levelSet f a

abbrev evaluateFlow (u : ℝ × X → X) (t : ℝ) := fun x => u (t, x)

structure LevelTrivialization (f : X → ℝ) (E : Set X) (u : ℝ × X → X)
    (a : ℝ) (I : Set ℝ) : Prop where
 closedRegion : IsClosed E
 connectedTimes : I.OrdConnected
 smoothAt : ∀ t ∈ I, ∀ x ∈ restrictedLevel E f a, SmoothAt u (t, x)
 initial : EqOn (evaluateFlow u a) id (restrictedLevel E f a)
 bijOn {t} : t ∈ I → BijOn (evaluateFlow u t) (restrictedLevel E f a) (restrictedLevel E f t)
 localDiffeoAt {t x} : t ∈ I → x ∈ restrictedLevel E f a → LocalDiffeoAt (evaluateFlow u t) x
 shiftsLevel {t x} : t ∈ I → x ∈ restrictedLevel E f a →
    f ∘ (evaluateFlow u t) =ᶠ[𝓝 x] fun y => t - a + f y

variable [l : MorseData f]

lemma restrictedLevel_compact (p : IsClosed E) (a) : IsCompact (restrictedLevel E f a) :=
 (levelSet_compact f a).inter_left p

abbrev shift (a : ℝ) (u : ℝ × X → X) := fun z : ℝ × X => u (z.1-a, z.2)

theorem exists_level_trivialization (p : IsClosed E)
   (s : ∀ x ∈ restrictedLevel E f c, TransverseFlow f v x)
   (j : ∀ x ∈ restrictedLevel E f c, ∀ᶠ z in 𝓝 (0,x), z.2 ∈ E ↔ v z ∈ E) :
 ∃ I ∈ 𝓝 c, LevelTrivialization f E (shift c v) c I := by
 let H := restrictedLevel E f c
 let u := shift c v
 have k : IsCompact H := restrictedLevel_compact p _
 have covers : ∀ᶠ d in 𝓝 c, SurjOn (evaluateFlow u d) H (restrictedLevel E f d) := by
    let K := E ∩ sublevelSet f (c+1)
    have i : IsCompact K := (l.sublevelChart (c+1)).inter_left p
    have h := i.eventually_forall_fiber l.morsePresentation.cont.continuousOn (y := c)
      (p := fun y => y ∈ evaluateFlow u (f y) '' H) (by
        intro x m e
        have nx : x ∈ H := ⟨m.1, e⟩
        have q := s x nx
        have w := q.localDiffeoAt_track.image_mem_nhds (q.shiftsLevel.and (j x nx))
        have ee : track v (0, x) = (f x - c, x) :=
          Prod.ext (sub_eq_zero.mpr e).symm q.initial.eq_of_nhds
        rw [ee] at w
        filter_upwards [(((l.morsePresentation.cont.continuousAt.sub continuousAt_const).prodMk
           continuousAt_id).eventually w).filter_mono nhdsWithin_le_nhds,
           self_mem_nhdsWithin] with y a b
        obtain ⟨z, ⟨e, i⟩, r⟩ := a
        change (z.1, v z) = (f y - c, y) at r
        obtain ⟨t, u⟩ := Prod.mk.inj r
        change f (v z) = _ at e
        exact ⟨z.2, ⟨i.mpr (u.symm ▸ b.1), show f z.2 = c from by
              rw [t, u] at e; linarith⟩, by rw [show evaluateFlow _ _ _ = v (f y - c, z.2) from rfl,←t]; exact u⟩)
    filter_upwards [h, Iio_mem_nhds (show c < c+1 by simp)] with t a g
    rintro y ⟨m, e⟩
    have q : f y = t := e
    exact q ▸ a _ ⟨m, q.le.trans (le_of_lt g)⟩ e

 obtain ⟨U, o, h, w⟩ := (transverseFlow_diffeoOn s).extends_to_open (isCompact_singleton.prod k)
 have d := k.eventually_uniform_on_compact (y := (0 : ℝ)) (q := fun t y => (t, y) ∈ U ∧
    f ∘ v =ᶠ[𝓝 (t,y)] (fun z => z.1 + f z.2) ∧ (y ∈ E ↔ v (t,y) ∈ E))
    fun x m => (o.eventually_mem (show ((0 : ℝ), x) ∈ U from h ⟨rfl, m⟩)).and
      ((eventually_eventuallyEq_nhds.mpr (s x m).shiftsLevel).and (j x m))
 have T : Tendsto (fun d => d-c) (𝓝 c) (𝓝 0) := by simpa using (tendsto_id (x := 𝓝 c)).sub_const c
 obtain ⟨a, b, q, ab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (covers.and (T.eventually d))
 have i (t) (m : t ∈ Ioo a b) (x) (n : x ∈ H) := (ab m).2 x n
 refine ⟨_, isOpen_Ioo.mem_nhds q,
    ⟨p, ordConnected_Ioo, fun t m x n => ?_,?_,?_,?_,?_⟩⟩
 · exact (((SmoothAt.fst _).sub (.const _ c)).mk (.snd _)).thenComp
       (g := v) ((w.smoothAt _ (i t m x n).1).thenComp (.snd _))
 · exact fun x n => by simp [evaluateFlow, shift, (s x n).initial.eq_of_nhds]
 · intro t m
   refine ⟨fun x n => ⟨(i t m x n).2.2.mp n.1,?_⟩, fun x n y q e =>
         congr_arg Prod.snd (w.injOn (i t m x n).1 (i t m y q).1 (Prod.ext rfl e)), (ab m).1⟩
   exact (i t m x n).2.1.eq_of_nhds.trans (by simp [show f x = c from n.2])
 · exact fun {t x} m n => (w.localDiffeoAt _ (i _ m _ n).1).of_track
 exact fun {t x} m n => (i _ m _ n).2.1.comp_tendsto (continuousAt_const.prodMk continuousAt_id)

theorem LevelTrivialization.change_base_level [Nonempty X] (h : LevelTrivialization f E u c I)
    (g : a ∈ I) :
 ∃ v, LevelTrivialization f E v a I ∧
    ∀ t, ∀ x ∈ restrictedLevel E f c, v (t, u (a, x)) = u (t, x) := by
 have p : DiffeoOn (evaluateFlow u a) (restrictedLevel E f c) :=
    ⟨fun _ m => h.localDiffeoAt g m, (h.bijOn g).injOn⟩
 obtain ⟨r, b⟩ := p.embeddingOn.exists_leftInverseGerms (restrictedLevel_compact h.closedRegion c)
 have q (x) (m : x ∈ restrictedLevel E f c) :=
    (b x m).inverseGerms_of_dim_eq (p.localDiffeoAt _ m).same
 have z {x} (m : x ∈ restrictedLevel E f a) :
     r x ∈ restrictedLevel E f c ∧ InverseGerms r (evaluateFlow u a) x := by
    obtain ⟨x, n, rfl⟩ := (h.bijOn g).surjOn m
    exact ⟨(q x n).leftInverse_apply.symm ▸ n, (q x n).flip⟩
 refine ⟨fun w => u (w.1, r w.2), ⟨h.closedRegion, h.connectedTimes, fun t i x m =>
     ((SmoothAt.fst _).mk ((z m).2.localDiffeoAt.smoothAt.comp (.snd _))).thenComp (h.smoothAt _ i _ (z m).1),
     fun x m => (z m).2.leftInverse_apply,
     fun i => (h.bijOn i).comp (BijOn.symm ⟨fun _ m => (z m).2.leftInverse_apply, fun _ m => (q _ m).leftInverse_apply⟩ (h.bijOn g)),
     fun {t x} i m => (z m).2.localDiffeoAt.join (h.localDiffeoAt i (z m).1),?_⟩,
     fun t x m => by simp only [show r (u (a, x)) = x from (q _ m).leftInverse_apply]⟩
 intro t x i m
 filter_upwards [(z m).2.smoothAt.continuousAt.eventually
    ((h.shiftsLevel i (z m).1).and (h.shiftsLevel g (z m).1)), (z m).2.leftInverseNear] with y h e
 exact h.1.trans (by
     have k := h.2
     rw [comp_apply, show evaluateFlow u a _ = y from e] at k
     linarith)

def levelRestriction (E : Set X) (f : X → ℝ) (t : ℝ) := (Subtype.val : levelSet f t → X) ⁻¹' E

variable [dB : Nonempty (levelSet f b)]

def levelEndpoint (f : X → ℝ) (u : ℝ × X → X) (a b : ℝ)
    [Nonempty (levelSet f b)] (x : levelSet f a) : levelSet f b :=
 toSubtypeOrDefault _ (evaluateFlow u b x.val)

omit l in
lemma LevelTrivialization.end_eq (p : LevelTrivialization f E u a I) (i : b ∈ I) {x : levelSet f a}
     (m : x ∈ levelRestriction E f a) :
    (levelEndpoint f u a b x).val = evaluateFlow u b x.val :=
  toSubtypeOrDefault_eq ((p.bijOn i).mapsTo (show x.val ∈ restrictedLevel _ _ _ from ⟨m, x.prop⟩)).2

omit l in
lemma LevelTrivialization.end_bij (p : LevelTrivialization f E u a I) (i : b ∈ I) :
   BijOn (levelEndpoint f u a b) (levelRestriction E f a) (levelRestriction E f b) := by
 -- conjugate via Subtype.val
 refine ⟨fun x m => ?_, fun x m y n q => Subtype.ext ((p.bijOn i).injOn ⟨m, x.prop⟩ ⟨n, y.prop⟩
         ((p.end_eq i m).symm.trans ((congr_arg Subtype.val q).trans (p.end_eq i n)))),?_⟩
 · exact (show _ ∈ E by rw [p.end_eq i m]; exact ((p.bijOn i).mapsTo ⟨m, x.prop⟩).1)
 intro y n
 obtain ⟨x, m, e⟩ := (p.bijOn i).surjOn (show y.val ∈ _ from ⟨n, y.prop⟩)
 exact ⟨⟨x, m.2⟩, m.1, Subtype.ext ((p.end_eq i (x := ⟨x, m.2⟩) m.1).trans e)⟩

open scoped Levels

lemma LevelTrivialization.end_diffeoOn [RegularLevel f a] [RegularLevel f b]
    (p : LevelTrivialization f E u a I) (i : b ∈ I) :
   DiffeoOn (levelEndpoint f u a b) (levelRestriction E f a) := by
 refine ⟨fun x m => ImmersionAt.localDiffeoAt_of_dim_eq (immersion_of_subtype_val (levelSet_immersionAt _)
     (((levelSet_immersionAt x).join (p.localDiffeoAt i ⟨m, x.prop⟩).toImmersionAt).congrNear ?_))
      ((levelSet_height x).trans (levelSet_height _).symm), (p.end_bij i).injOn⟩
 filter_upwards [continuous_subtype_val.continuousAt.eventually
        (p.shiftsLevel i (show x.val ∈ restrictedLevel E f a from ⟨m, x.prop⟩))] with y e
 have eq : f (evaluateFlow u b y.val) = b :=
     e.trans (by rw [show f y.val = a from y.prop]; simp)
 exact toSubtypeOrDefault_eq eq

end DifferentialTopology.Handles

end

end

end OAI
