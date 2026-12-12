import OAI.Geometry.Skein.CylinderMovie.Composition
import OAI.Geometry.Skein.CylinderMovie.SkeinPresentation

/-!
Reparametrization gives the naturality of moving placements. Binary placement respects splicing,
reflection and phase forgetting.
-/

/-! Temporal compression and naturality. -/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
variable {x y z w : DecoratedTangle b}

structure Reparam where
  f : ℝ → ℝ
  left : f 0 = 0
  right : f 1 = 1
  tweens : Tweens R unitIntervalSet f

namespace Reparam

def full : Reparam := ⟨id, rfl, rfl, .refl⟩

def flattenedEnds : Reparam := ⟨transition, transition_zero, transition_one, transition_change⟩

private lemma transition_lo {t : ℝ} (h : t ≤ 1/3) : transition t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma transition_hi {t : ℝ} (h : 2/3 ≤ t) : transition t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

def finalSlice : CylinderMovie.Reparam where
  f t := transition (2*t-1)
  left := transition_lo (by norm_num)
  right := transition_hi (by norm_num)
  tweens := ⟨fun _ _ => transition_span _,
    fun _ _ => (smoothAt_of_global (A := R) (B := R)
      (transition_cd.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff _).smoothGermWithin⟩

def earlyReparam : CylinderMovie.Reparam where
  f t := transition (2*t)
  left := transition_lo (by norm_num)
  right := transition_hi (by norm_num)
  tweens := ⟨fun _ _ => transition_span _,
    fun _ _ => (smoothAt_of_global (A := R) (B := R)
      (transition_cd.comp (contDiff_const.mul contDiff_id)).contMDiff _).smoothGermWithin⟩

lemma finalSlice_low (t : OpenUnit) : finalSlice.f (lower t).val = 0 :=
  transition_lo (show 2 * (t.val/2) - 1 ≤ 1/3 by linarith [t.property.2])

lemma finalSlice_high (t : OpenUnit) : finalSlice.f (upper t).val = transition t.val :=
  congrArg transition (show 2 * ((1+t.val)/2) - 1 = t.val by ring)

lemma soon_low (t : OpenUnit) : earlyReparam.f (lower t).val = transition t.val :=
  congrArg transition (show 2 * (t.val/2) = t.val by ring)

lemma soon_high (t : OpenUnit) : earlyReparam.f (upper t).val = 1 :=
  transition_hi (show 2/3 ≤ 2 * ((1+t.val)/2) by linarith [t.property.1])

lemma finalSlice_seam : ∀ᶠ t in 𝓝 midTime, finalSlice.f t.val = 0 := by
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (gt_mem_nhds (show midTime.val < 2/3 by unfold midTime; norm_num))] with t ht
  exact transition_lo (by linarith)

lemma soon_seam : ∀ᶠ t in 𝓝 midTime, earlyReparam.f t.val = 1 := by
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (lt_mem_nhds (show 1/3 < midTime.val by unfold midTime; norm_num))] with t ht
  exact transition_hi (by linarith)

lemma ext {p q : CylinderMovie.Reparam} (e : p.f = q.f) : p = q := by
  cases p; cases q; congr

def interpolateIdentity (p : CylinderMovie.Reparam) (r : ℝ) : CylinderMovie.Reparam where
  f t := lerp (transition r) t (p.f t)
  left := by simp [lerp,p.left]
  right := by simp [lerp,p.right]
  tweens := lerp_mem_unitInterval (.const _ (transition_span r)) .refl p.tweens

lemma fade_zero (p : CylinderMovie.Reparam) : p.interpolateIdentity 0 = full :=
  ext (funext fun _ => by simp [interpolateIdentity, lerp, transition_zero, full])

lemma fade_one (p : CylinderMovie.Reparam) : p.interpolateIdentity 1 = p :=
  ext (funext fun _ => by simp [interpolateIdentity, lerp, transition_one])

lemma fade_tweens (p : CylinderMovie.Reparam) :
    Tweens (R.prod R) unitSquareSet (fun z => (p.interpolateIdentity z.1).f z.2) :=
  lerp_mem_unitInterval (transition_change.comp first) second (p.tweens.comp second)

private lemma fade_near (p : CylinderMovie.Reparam) {x : ℝ} (hx : x ∈ unitIntervalSet)
    (he : p.f x = x)
    {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[unitIntervalSet] x, P t) :
    ∀ᶠ t in 𝓝[unitIntervalSet] x, ∀ r, P ((p.interpolateIdentity r).f t) := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hi⟩ :=
    (nhds_basis_Ioo _).eventually_iff.mp (eventually_nhdsWithin_iff.mp h)
  have hn := Ioo_mem_nhds ha hb
  have k : Tendsto p.f (𝓝[unitIntervalSet] x) (𝓝 x) := by
    have hp : Tendsto p.f (𝓝[unitIntervalSet] x) (𝓝 (p.f x)) := p.tweens.cts x hx
    rwa [he] at hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn, k.eventually hn, self_mem_nhdsWithin]
    with t ht hu hw r
  exact hi ((convex_Ioo (𝕜 := ℝ) a b) ht hu (sub_nonneg.mpr (transition_span r).2)
    (transition_span r).1 (sub_add_cancel ..)) ((p.interpolateIdentity r).tweens.maps hw)

lemma fade_matchingEnds (p : CylinderMovie.Reparam) {X : Type*} {g : ℝ → X}
    (hg : ConstantNearEnds g) :
    MatchingEnds unitIntervalSet (fun r => g ∘ (p.interpolateIdentity r).f) where
  left := by
    filter_upwards [fade_near p zero01 p.left hg.1] with t ht r _
    exact (ht r).trans (congrArg g (p.interpolateIdentity r).left).symm
  right := by
    filter_upwards [fade_near p one01 p.right hg.2] with t ht r _
    exact (ht r).trans (congrArg g (p.interpolateIdentity r).right).symm

private lemma tendsto_of_fixed (p : CylinderMovie.Reparam) (x : ℝ) (hx : x ∈ unitIntervalSet)
    (he : p.f x = x) :
    Tendsto p.f (𝓝[unitIntervalSet] x) (𝓝[unitIntervalSet] x) := by
  have h := (p.tweens.cts x hx).tendsto_nhdsWithin p.tweens.maps
  rwa [he] at h

end Reparam

lemma ConstantNearEnds.reparam {X : Type*} {g : ℝ → X} (h : ConstantNearEnds g)
    (p : CylinderMovie.Reparam) :
    ConstantNearEnds (g ∘ p.f) :=
  ⟨((p.tendsto_of_fixed _ zero01 p.left).eventually h.1).mono fun _ h =>
      h.trans (congrArg g p.left).symm,
    ((p.tendsto_of_fixed _ one01 p.right).eventually h.2).mono fun _ h =>
      h.trans (congrArg g p.right).symm⟩

def ObjectPath.reparam (j : ObjectPath x y) (p : CylinderMovie.Reparam) : ObjectPath x y :=
  ⟨j.curve ∘ p.f, (congrArg _ p.left).trans j.start, (congrArg _ p.right).trans j.finish,
    j.smoothFamily.reparam p.tweens⟩

variable {F G : Unary b c}

def OperationPath.reparam (r : OperationPath F G) (p : CylinderMovie.Reparam) : OperationPath F G :=
  ⟨r.curve ∘ p.f, (congrArg _ p.left).trans r.start, (congrArg _ p.right).trans r.finish,
    r.smoothFamily.reparam p.tweens⟩

lemma isotopic_reparam {u v : DecoratedTangle b} {A : CylinderMovie.Reparam → Movie K u v}
    (p : CylinderMovie.Reparam)
    (ha : PictureFamily R unitIntervalSet (fun q => A (p.interpolateIdentity q))) :
    Isotopic (A Reparam.full) (A p) := by
  have h : Isotopic (A (p.interpolateIdentity 0)) (A (p.interpolateIdentity 1)) := ha.motion
  rwa [p.fade_zero, p.fade_one] at h

variable [HasMovieOperations]

lemma run_reparam (K : BallOperations) (j : ObjectPath x y) (hj : ConstantNearEnds j.curve)
    (p : CylinderMovie.Reparam) :
    Isotopic (j.traceMovie K hj) ((j.reparam p).traceMovie K (hj.reparam p)) :=
  isotopic_reparam (A := fun p => (j.reparam p).traceMovie K (hj.reparam p)) p
    (PictureFamily.run K _ (j.smoothFamily.reparam p.fade_tweens) (p.fade_matchingEnds hj))

lemma run_trace (K : BallOperations) (j : ObjectPath x y) (hj : ConstantNearEnds j.curve) :
    Isotopic (j.traceMovie K hj) (j.trace K) :=
  run_reparam K j hj .flattenedEnds

lemma placeAlong_reparam (r : OperationPath F G) (hr : ConstantNearEnds r.curve)
    (p : CylinderMovie.Reparam) (a : Movie K x y) :
    Isotopic (placeAlong r hr a) (placeAlong (r.reparam p) (hr.reparam p) a) :=
  isotopic_reparam (A := fun p => placeAlong (r.reparam p) (hr.reparam p) a) p
    ((PictureFamily.const a).placeAlong _ (r.smoothFamily.reparam p.fade_tweens)
      (p.fade_matchingEnds hr) (show IsCompact unitIntervalSet from isCompact_Icc))

lemma Isotopic.placeAlong (r : OperationPath F G) (hr : ConstantNearEnds r.curve)
    {a a' : Movie K x y}
    (m : Isotopic a a') :
    Isotopic (placeAlong r hr a) (placeAlong r hr a') :=
  (placeAlong_lays r hr K x y).motion m

lemma placeAlong_flattenedEnds_idle (K : BallOperations) (r : OperationPath F G)
    (x : DecoratedTangle b) :
    placeAlong (r.reparam .flattenedEnds) (constantNearEnds_transition _) (idle K x) =
      (r.onAct x).trace K :=
  eq_run _ _ _
    ((placeAlong_spec (r.reparam .flattenedEnds) (constantNearEnds_transition _) (idle K x)).traces
      (r.reparam .flattenedEnds).operationFamily (still_traces K x))

lemma placedAlong_onAct (K : BallOperations) (r : OperationPath F G) (x : DecoratedTangle b) :
    PlacedAlong (r.reparam .flattenedEnds).restrictedPath (idle K x).val
      ((r.onAct x).trace K).val := by
  rw [← placeAlong_flattenedEnds_idle]
  exact placeAlong_spec ..

omit [HasMovieOperations] in
lemma placeAlong_joint {a g k : Picture K M} {v w z : Picture K N}
    {f : OpenUnit → Unary b c} (hf : OperationFamily f)
    (hm : ∀ᶠ t in 𝓝 midTime, f t = F)
    (ha : Spliced a y g k) (hv : Spliced v (applyUnary F y) w z)
    (lo : PlacedAlong (f ∘ lower) g w)
    (hi : PlacedAlong (f ∘ upper) a v) :
    PlacedAlong f k z := by
  obtain rfl := hm.self_of_nhds
  exact placeAlong_spliced hf hm ha hv lo hi

theorem placeAlong_finalSlice (r : OperationPath F G) (hr : ConstantNearEnds r.curve)
    (a : Movie K x y) :
    Isotopic (placeAlong r hr a)
      (splice ((r.onAct y).trace K) (placeUnary F a)) := by
  refine (placeAlong_reparam r hr .finalSlice a).trans ?_
  refine (Isotopic.placeAlong _ _ (idle_splice a).symm).trans ?_
  suffices e : placeAlong (r.reparam .finalSlice) (hr.reparam .finalSlice) (splice (idle K y) a) =
      splice ((r.onAct y).trace K) (placeUnary F a) by rw [e]; exact .refl _
  symm
  apply eq_placeAlong
  refine placeAlong_joint (f := (r.reparam .finalSlice).restrictedPath)
    (r.reparam .finalSlice).operationFamily
    (Reparam.finalSlice_seam.mono fun _ h => (congrArg r.curve h).trans r.start)
    (splice_spec ..) (splice_spec ..) ?_ ?_
  · rw [show (r.reparam .finalSlice).restrictedPath ∘ lower = (fun _ => F) from
      funext fun _ => (congrArg r.curve (Reparam.finalSlice_low _)).trans r.start]
    exact (placeUnary_spec F a).placedAlong
  · rw [show (r.reparam .finalSlice).restrictedPath ∘ upper =
        (r.reparam .flattenedEnds).restrictedPath from
      funext fun _ => congrArg r.curve (Reparam.finalSlice_high _)]
    exact placedAlong_onAct ..

theorem placeAlong_soon (r : OperationPath F G) (hr : ConstantNearEnds r.curve) (a : Movie K x y) :
    Isotopic (placeAlong r hr a)
      (splice (placeUnary G a) ((r.onAct x).trace K)) := by
  refine (placeAlong_reparam r hr .earlyReparam a).trans ?_
  refine (Isotopic.placeAlong _ _ (splice_idle a).symm).trans ?_
  suffices e :
      placeAlong (r.reparam .earlyReparam) (hr.reparam .earlyReparam) (splice a (idle K x)) =
      splice (placeUnary G a) ((r.onAct x).trace K) by rw [e]; exact .refl _
  symm
  apply eq_placeAlong
  refine placeAlong_joint (f := (r.reparam .earlyReparam).restrictedPath)
    (r.reparam .earlyReparam).operationFamily
    (Reparam.soon_seam.mono fun _ h => (congrArg r.curve h).trans r.finish)
    (splice_spec ..) (splice_spec ..) ?_ ?_
  · rw [show (r.reparam .earlyReparam).restrictedPath ∘ lower =
        (r.reparam .flattenedEnds).restrictedPath from
      funext fun _ => congrArg r.curve (Reparam.soon_low _)]
    exact placedAlong_onAct ..
  · rw [show (r.reparam .earlyReparam).restrictedPath ∘ upper = (fun _ => G) from
      funext fun _ => (congrArg r.curve (Reparam.soon_high _)).trans r.finish]
    exact (placeUnary_spec G a).placedAlong

theorem placeUnary_natural (r : OperationPath F G) (a : Movie K x y) :
    Isotopic (splice ((r.onAct y).trace K) (placeUnary F a))
      (splice (placeUnary G a) ((r.onAct x).trace K)) := by
  have brake t : Isotopic ((r.onAct t).trace K) (((r.reparam .flattenedEnds).onAct t).trace K) :=
    run_trace K (r.onAct t).flattenEnds (r.onAct t).flattenEnds_constantNearEnds
  refine ((brake y).splice (.refl _)).trans ?_
  refine (placeAlong_finalSlice (r.reparam .flattenedEnds) (constantNearEnds_transition r.curve)
      a).symm.trans ?_
  exact (placeAlong_soon ..).trans ((Isotopic.refl _).splice (brake x).symm)

/-! ## Placement identities -/

lemma placeUnary_trace (K : BallOperations) (F : Unary b c) (j : ObjectPath x y) :
    placeUnary F (j.trace K) = (j.apply F).trace K :=
  eq_run _ _ _
    ((placeUnary_spec F (j.trace K)).placedAlong.traces
      (OperationPath.constant F).operationFamily (j.flattenEnds.run_spec K j.flattenEnds_constantNearEnds))

lemma placeUnary_idle (F : Unary b c) (K : BallOperations) (x : DecoratedTangle b) :
    placeUnary F (idle K x) = idle K (applyUnary F x) := by
  rw [← run_constant K x, ← run_constant K (applyUnary F x)]
  exact placeUnary_trace K F (.constant x)

lemma placeUnary_self (a : Movie K x y) :
    placeUnary (selfOp b) a = a := by
  symm
  refine eq_placeUnary (selfOp b) a a ⟨gaugePull_id _, ?_, ?_⟩
  · change _ = a.val.labeledGerms.map (LabeledGerm.map _ id)
    rw [LabeledGerm.map_id, List.map_id]
  · exact fun _ _ h => (h ⟨_, rfl⟩).elim

lemma placeUnary_nest (G : Unary c d) (F : Unary b c) (a : Movie K x y) :
    placeUnary (nest G F) a = placeUnary G (placeUnary F a) := by
  symm
  refine eq_placeUnary (nest G F) a (placeUnary G (placeUnary F a)) ?_
  have m : PlacedAlong (fun _ => nest G F) a.val (placeUnary G (placeUnary F a)).val :=
    (placeUnary_spec F a).placedAlong.trans (placeUnary_spec G _).placedAlong
      (OperationPath.constant F).operationFamily (OperationPath.constant G).operationFamily
  exact m.unaryPlaced

lemma placeUnary_splice (F : Unary b c) (a : Movie K y z) (g : Movie K x y) :
    placeUnary F (splice a g) = splice (placeUnary F a) (placeUnary F g) := by
  symm
  apply eq_placeUnary
  exact (placeAlong_spliced (f := fun _ => F)
    (OperationPath.constant F).operationFamily (Eventually.of_forall fun _ => rfl)
    (splice_spec a g) (splice_spec ..)
    (placeUnary_spec F g).placedAlong (placeUnary_spec F a).placedAlong).unaryPlaced

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
variable {x y z w : DecoratedTangle b}

open SeparatingCut

lemma Isotopic.of_eq {a b : Movie K x y} (h : a = b) : Isotopic a b := by
  rw [h]; exact Isotopic.refl _

lemma via_map_swap {U V W : Manifold.Collars.OrientedManifold 4}
    (f : U.X → W.X) (g : V.X → W.X) (l : List (LabeledGerm K U)) (m : List (LabeledGerm K V)) :
    SignedPerm LabeledGerm.gradeZ
      (l.map (LabeledGerm.map W f) ++ m.map (LabeledGerm.map W g))
      (m.map (LabeledGerm.map W g) ++ l.map (LabeledGerm.map W f))
      (koszulSign (weight LabeledGerm.gradeZ l) (weight LabeledGerm.gradeZ m)) := by
  rw [← weight_mapLabeledGerm f, ← weight_mapLabeledGerm g m]
  exact SignedPerm.block ..

lemma degree_z (a : Movie K x y) :
    (CylinderMovie.degree a).1 = weight LabeledGerm.gradeZ a.val.labeledGerms := by
  simp [CylinderMovie.degree, boundaryShift, GermDiagram.degree_fst]

lemma Spliced.field_eq_of {a g v : Picture K M} (s : Spliced a y g v)
    {p : Field (CylinderMovie.Ambient M)}
    (lo : pullTimeField M TangleCategory.lower p = g.field) (hi : pullTimeField M TangleCategory.upper p = a.field)
    (mid : ∀ q, p (q, midTime) = still y (q, midTime)) :
    p = v.field :=
  congrArg GermDiagram.field ((show Spliced a y g { v with field := p } from ⟨lo, hi, mid, s.pins⟩).raw_unique s)

abbrev pullStaticField (F : Unary b c) := pullSlotField (fun _ => F)

lemma pullStaticField_splice (F : Unary b c)
    {a g v : Picture K M} {a' g' v' : Picture K N}
    (s : Spliced a y g v) (s' : Spliced a' (applyUnary F y) g' v')
    (lo : pullStaticField F g'.field = g.field)
    (hi : pullStaticField F a'.field = a.field) :
    pullStaticField F v'.field = v.field := by
  have hf : OperationFamily (fun _ => F) := (OperationPath.constant F).operationFamily
  apply s.field_eq_of
  · rw [pullStaticField, pullTimeField_pullSlot hf
        s.timePullbackL.admissibleReparametrization.smooth]
    rw [show pullTimeField N lower v'.field = _ from s'.lower]
    exact lo
  · rw [pullStaticField, pullTimeField_pullSlot hf
        s.timePullbackU.admissibleReparametrization.smooth]
    rw [show pullTimeField N upper v'.field = _ from s'.upper]
    exact hi
  · intro q
    exact pullSlot_still (Eventually.of_forall fun _ => rfl) _ (s'.seam _)

section
variable (F : Insertion e c)
variable {p q r : DecoratedTangle (e false)} {u v w : DecoratedTangle (e true)}

lemma panel_pullStaticField
    {a g l : Picture K (B false)} {b d k : Picture K (B true)}
    {hi lo mid tot : Picture K N}
    (s : Spliced a q g l) (t : Spliced b v d k)
    (hs : BinaryPlaced F a b hi) (ls : BinaryPlaced F g d lo)
    (m : Spliced hi (applyBinary F q v) lo mid)
    (n : BinaryPlaced F l k tot) :
    tot.field = mid.field := by
  change _ = ({mid with labeledGerms := tot.labeledGerms} : Picture K N).field
  refine congrArg GermDiagram.field (n.unique
    (z' := {mid with labeledGerms := tot.labeledGerms}) (Overlaid.binaryPlaced (x := q) (u := v) ⟨?_, ?_, n.pins, ?_⟩) q v)
  · exact pullStaticField_splice (v' := mid) (slotL F v) s m ls.fst hs.fst
  · exact pullStaticField_splice (v' := mid) (slotR F q) t m ls.snd hs.snd
  · rw [pairBox_field]
    rintro ⟨x, t⟩ hx
    rcases lt_trichotomy t midTime with h|h|h
    · obtain ⟨t, rfl⟩ := via_lower h
      exact (m.timePullbackL.still_iff _ _ _).mpr (ls.out q v hx)
    · subst t; exact m.seam _
    · obtain ⟨t, rfl⟩ := via_upper h
      exact (m.timePullbackU.still_iff _ _ _).mpr (hs.out q v hx)

variable [HasMovieOperations]

theorem placeBinary_splice_field
    (a : Movie K q r) (g : Movie K p q) (b : Movie K v w) (d : Movie K u v) :
    (placeBinary F (splice a g) (splice b d)).val.field =
      (splice (placeBinary F a b) (placeBinary F g d)).val.field :=
  panel_pullStaticField F (splice_spec a g) (splice_spec b d)
    (placeBinary_spec ..) (placeBinary_spec ..) (splice_spec ..) (placeBinary_spec ..)

theorem placeBinary_left (a : Movie K p q) (b : Movie K u v) :
    Isotopic (placeBinary F a b) (splice (placeUnary (slotL F v) a)
        (placeUnary (slotR F p) b)) := by
  rw [placeUnary_slotL, placeUnary_slotR]
  refine (Isotopic.placeBinary F (splice_idle a).symm (idle_splice b).symm).trans ?_
  apply Isotopic.of_eq
  apply Subtype.ext
  refine GermDiagram.ext (placeBinary_splice_field ..) ?_
  simp only [(splice_spec _ _).pins, (placeBinary_spec _ _ _).pins, idle, constantPicture,
    List.map_nil, List.nil_append, List.append_nil,
    List.map_map, ← LabeledGerm.map_comp]
  rfl

theorem placeBinary_right (a : Movie K p q) (b : Movie K u v) :
    ∃ z, Isotopic (placeBinary F a b) z ∧
      SignedPermutation z.val (CategoryTheory.BigradedDG.koszulSign (CylinderMovie.degree a)
          (CylinderMovie.degree b))
        (splice (placeUnary (slotR F q) b) (placeUnary (slotL F u) a)).val := by
  rw [placeUnary_slotL, placeUnary_slotR]
  refine ⟨_, Isotopic.placeBinary F (idle_splice a).symm (splice_idle b).symm,
      placeBinary_splice_field .., ?_⟩
  simp only [(splice_spec _ _).pins, (placeBinary_spec _ _ _).pins, idle, constantPicture,
    List.map_nil, List.nil_append, List.append_nil,
    List.map_map, ← LabeledGerm.map_comp]
  rw [CategoryTheory.BigradedDG.koszulSign, degree_z, degree_z]
  exact via_map_swap ..

end

lemma pullTimeField_comp (M : Manifold.Collars.CollaredPiece 2) {r s : OpenUnit → OpenUnit}
    (hr : ∀ t, SmoothAt openUnitInterval openUnitInterval r t) (hs : ∀ t,
        SmoothAt openUnitInterval openUnitInterval s t) (p) :
    pullTimeField M r (pullTimeField M s p) = pullTimeField M (s ∘ r) p :=
  funext fun z => gaugePull_comp_one (smooth_timeMap (hr z.2)) (smooth_timeMap (hs _)) _

lemma smooth_backward (t) : SmoothAt openUnitInterval openUnitInterval backward t :=
  LocalDiffeoAt.smoothAt (neg_backward.regular _)

lemma reverseTime_lower : backward ∘ lower = upper ∘ backward := by
  funext t; apply Subtype.ext; change 1-t.val/2 = (1+(1-t.val))/2; ring

lemma reverseTime_upper : backward ∘ upper = lower ∘ backward := by
  funext t; apply Subtype.ext; change 1-(1+t.val)/2 = (1-t.val)/2; ring

variable [HasMovieOperations]

lemma mirror_splice_field (a : Movie K y z) (g : Movie K x y) :
    (mirror (splice a g)).val.field =
      (splice (mirror g) (mirror a)).val.field := by
  apply (splice_spec ..).field_eq_of
  · change pullTimeField M lower (pullTimeField M backward _) = _
    rw [pullTimeField_comp _ (fun _ => LocalDiffeoAt.smoothAt (pos_lower _).regular)
        smooth_backward, reverseTime_lower,
      ← pullTimeField_comp _ smooth_backward (fun _ => LocalDiffeoAt.smoothAt (pos_upper _).regular)]
    exact congrArg (pullTimeField M backward) (splice_spec a g).upper
  · change pullTimeField M upper (pullTimeField M backward _) = _
    rw [pullTimeField_comp _ (fun _ => LocalDiffeoAt.smoothAt (pos_upper _).regular)
        smooth_backward, reverseTime_upper,
      ← pullTimeField_comp _ smooth_backward (fun _ => LocalDiffeoAt.smoothAt (pos_lower _).regular)]
    exact congrArg (pullTimeField M backward) (splice_spec a g).lower
  · intro q
    apply reversal_fixes (x := y)
    rw [show backward midTime = midTime by apply Subtype.ext; change 1-1/2 = (1 : ℝ)/2; norm_num]
    exact (splice_spec ..).seam _

lemma mirror_splice (a : Movie K y z) (g : Movie K x y) :
    SignedPermutation (mirror (splice a g)).val (CategoryTheory.BigradedDG.koszulSign
        (CylinderMovie.degree a) (CylinderMovie.degree g))
      (splice (mirror g) (mirror a)).val := by
  refine ⟨mirror_splice_field .., ?_⟩
  rw [(splice_spec ..).pins]
  simp only [mirror, reflectedPicture, (splice_spec _ _).pins,
    List.map_append, List.map_map, ← LabeledGerm.map_comp]
  rw [show (Prod.map id backward) ∘ upperMap M =
    lowerMap M.neg ∘ (Prod.map id backward) from
    funext fun z => Prod.ext rfl (congrFun reverseTime_upper z.2),
    show (Prod.map id backward) ∘ lowerMap M =
    upperMap M.neg ∘ (Prod.map id backward) from
      funext fun z => Prod.ext rfl (congrFun reverseTime_lower z.2),
    CategoryTheory.BigradedDG.koszulSign, degree_z, degree_z]
  exact via_map_swap ..

lemma mirror_idle (K : BallOperations) (x : DecoratedTangle b) :
    mirror (idle K x) = idle K x.opposite :=
  Subtype.ext (GermDiagram.ext (reversal_still x) rfl)

omit [HasMovieOperations] in
lemma transition_dual (t : ℝ) : transition (1-t) = 1 - transition t := by
  rw [transition, transition, show 3*(1-t)-1 = 1-(3*t-1) by ring]
  generalize 3*t-1 = x
  rw [Real.smoothTransition, Real.smoothTransition,
    sub_sub_cancel, eq_sub_iff_add_eq, add_comm (expNegInvGlue (1-x)), ← add_div,
    add_comm (expNegInvGlue (1-x)), div_self (Real.smoothTransition.pos_denom _).ne']

lemma mirror_trace (K : BallOperations) (j : ObjectPath x y) :
    mirror (j.trace K) = j.minus.reverse.trace K := by
  have h := j.flattenEnds.run_spec K j.flattenEnds_constantNearEnds
  apply eq_run
  constructor
  · change (j.flattenEnds.traceMovie ..).val.labeledGerms.map _ = []
    rw [h.pins]; rfl
  · intro t
    refine (slice_pullTime (a := (j.trace K).val) (smooth_backward t)).trans
      ((h.slices _).trans ?_)
    change (j.curve (transition (1-t.val))).field = (j.curve (1-transition t.val)).field
    rw [transition_dual]

lemma mirror_placeUnary (F : Unary b c) (a : Movie K x y) :
    mirror (placeUnary F a) = placeUnary F.opposite (mirror a) := by
  refine eq_placeUnary F.opposite (mirror a) _ ?_
  have g := placeUnary_spec F a
  constructor
  · change pullStaticField F (pullTimeField N backward _) = pullTimeField M backward _
    rw [show a.val.field = pullStaticField F (placeUnary F a).val.field from g.field.symm,
        pullStaticField,
      pullTimeField_pullSlot (f := fun _ => F) ((OperationPath.constant F).operationFamily : OperationFamily (fun _ => F)) smooth_backward]
    rfl
  · simp only [mirror, reflectedPicture, g.pins, List.map_map, ← LabeledGerm.map_comp]; rfl
  · rintro w ⟨q, t⟩ hq
    exact (reversal_fixes (x := applyUnary F x) (g.out x hq)).trans
      (gaugePull_mono (frame_out F.opposite x.opposite w hq))

lemma forgetPhaseMovie_trace (K : BallOperations) (j : ObjectPath x y) :
    forgetPhaseMovie (j.trace K) = j.forget.trace K := by
  have h := j.flattenEnds.run_spec K j.flattenEnds_constantNearEnds
  apply eq_run
  exact ⟨h.pins, fun t => (look_forgetPhase _ 1 _).trans (congrArg forgetPhase (h.slices t))⟩

lemma forgetPhaseMovie_splice (a : Movie K y z) (g : Movie K x y) :
    forgetPhaseMovie (splice a g) = splice (forgetPhaseMovie a) (forgetPhaseMovie g) := by
  have h := splice_spec a g
  apply eq_splice
  constructor
  · exact (look_forgetPhase _ 1 _).trans (congrArg forgetPhase h.lower)
  · exact (look_forgetPhase _ 1 _).trans (congrArg forgetPhase h.upper)
  · intro q; rw [still_forget]; exact congrArg forgetPhaseAt (h.seam q)
  · exact h.pins

lemma forgetPhaseMovie_placeUnary (F : Unary b c) (a : Movie K x y) :
    forgetPhaseMovie (placeUnary F a) =
      Movie.cast (placeUnary F.forget (forgetPhaseMovie a)) (applyUnary_forget F x)
        (applyUnary_forget F y) := by
  have g := placeUnary_spec F a
  apply Subtype.ext
  change (Movie.cast (forgetPhaseMovie (placeUnary F a))
    (applyUnary_forget F x).symm (applyUnary_forget F y).symm).val = (placeUnary F.forget (forgetPhaseMovie a)).val
  apply congrArg Subtype.val
  apply eq_placeUnary
  constructor
  · exact (look_forgetPhase _ _ _).trans (congrArg forgetPhase g.field)
  · exact g.pins
  · intro w z hz
    refine Eq.trans ?_ (gaugePull_mono (frame_out F.forget x.forget w hz))
    change (forgetPhaseMovie (placeUnary F a)).val.field z = still _ z
    rw [applyUnary_forget, still_forget]
    exact congrArg forgetPhaseAt (g.out x hz)

lemma CylinderModels.reflection_iso (k : CylinderModels K) {x y : DecoratedTangle b}
    (a : CylinderMovie.SkeinModule K x y) :
    (k.reflection h).map ((k.skeinPresentation h).homologyEquiv a) =
      (k.skeinPresentation h).homologyEquiv (reflectionEquiv K x y a) := by
  induction a using skeinModule_induction with
  | onGenerator => rw [reflectionEquiv_classOf,(k.skeinPresentation h).class_eq,(k.skeinPresentation h).class_eq,k.mirror]
  | zero => simp
  | add => simp only [map_add, *]
  | smul => simp only [map_smul, *]

lemma CylinderModels.reflection_ff (k : CylinderModels K) (x y : DecoratedTangle b) :
    Bijective ((k.reflection h).map (x := x) (y := y)) := by
  rw [← (k.skeinPresentation h).homologyEquiv.bijective.of_comp_iff]
  rw [show _ ∘ _ = (k.skeinPresentation h).homologyEquiv ∘ (reflectionEquiv K x y) from
    funext fun _ => k.reflection_iso _]
  exact (k.skeinPresentation h).homologyEquiv.bijective.comp (reflectionEquiv ..).bijective

lemma CylinderModels.phaseForgetful_iso (k : CylinderModels K) {x y : DecoratedTangle b}
    (a : CylinderMovie.SkeinModule K x y) :
    (k.phaseForgetful h).map ((k.skeinPresentation h).homologyEquiv a) =
      (k.skeinPresentation .bare).homologyEquiv (forgetMap K x y a) := by
  induction a using skeinModule_induction with
  | onGenerator => rw [forgetMap_classOf,(k.skeinPresentation h).class_eq,(k.skeinPresentation .bare).class_eq,k.forgetPhaseMovie]
  | zero => simp
  | add => simp only [map_add, *]
  | smul => simp only [map_smul, *]

lemma CylinderModels.phaseForgetful_ff_iff (k : CylinderModels K) (x y : DecoratedTangle b) :
    Bijective ((k.phaseForgetful h).map (x := x) (y := y)) ↔ Bijective (forgetMap K x y) := by
  rw [← (k.skeinPresentation h).homologyEquiv.bijective.of_comp_iff]
  rw [show _ ∘ _ = (k.skeinPresentation .bare).homologyEquiv ∘ (forgetMap K x y) from
    funext fun _ => k.phaseForgetful_iso _]
  exact (k.skeinPresentation .bare).homologyEquiv.bijective.of_comp_iff' _

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
variable {x y z w : DecoratedTangle b}

def doubleReflectionOp (b : Background h M) : Unary b b.opposite.opposite where
  placements _ := {
    f := id
    preservesOrientation := by
      change Manifold.Orientation.PreservesOrientation _ M.inside.orientation.neg.neg id
      rw [Manifold.TangentOrientation.AtlasOrientation.neg_neg]
      exact Manifold.Orientation.PreservesOrientation.identity _
    inj := injective_id }
  disjoint_ranges := (selfOp b).disjoint_ranges
  insertRaw a := undecoratedOpposite _ (undecoratedOpposite _ (a ()))
  pull_insertRaw := (selfOp b).pull_insertRaw
  insertRaw_eq_off := (selfOp b).insertRaw_eq_off
  gauges := (selfOp b).gauges
  gaugeOn := (selfOp b).gaugeOn
  insert a := (a ()).opposite.opposite
  underlying_insert _ := rfl
  pull_insert := (selfOp b).pull_insert
  insert_eq_off := (selfOp b).insert_eq_off

variable [HasMovieOperations]

lemma mirror_mirror (a : Movie K x y) :
    mirror (mirror a) = placeUnary (doubleReflectionOp b) a := by
  apply eq_placeUnary (doubleReflectionOp b) a
  constructor
  · exact (gaugePull_id (reversal M (reversal M a.val.field))).trans (reversal_involutive M _)
  · simp only [mirror, reflectedPicture, List.map_map, ← LabeledGerm.map_comp]
    exact congrArg (fun f => a.val.labeledGerms.map (LabeledGerm.map _ f))
      (funext (mirrorMap_involutive M))
  · exact fun _ _ h => (h ⟨_, rfl⟩).elim

lemma mirror_forgetPhaseMovie (a : Movie K x y) :
    mirror (forgetPhaseMovie a) = forgetPhaseMovie (mirror a) :=
  Subtype.ext (GermDiagram.ext (look_forgetPhase _ _ _) rfl)

lemma CylinderModels.reflection_reflection (k : CylinderModels K) (a : (k.obj h).Hom x y) :
    (k.reflection h).map ((k.reflection h).map a) = (k.obj h).send (doubleReflectionOp b) a := by
  induction a using (k.skeinPresentation h).induction with
  | release a => rw [← k.mirror, ← k.mirror, mirror_mirror,
      (k.skeinPresentation h).placeUnary (doubleReflectionOp b) a]
  | zero => simp only [map_zero]
  | add => simp only [map_add, *]
  | smul => simp only [map_smul, *]

lemma CylinderModels.reflection_phaseForgetful (k : CylinderModels K) (a : (k.obj h).Hom x y) :
    (k.reflection .bare).map ((k.phaseForgetful h).map a) = (k.phaseForgetful h).map
      ((k.reflection h).map a) := by
  induction a using (k.skeinPresentation h).induction with
  | release a => rw [← k.forgetPhaseMovie, ← k.mirror, mirror_forgetPhaseMovie, k.forgetPhaseMovie, k.mirror]
  | zero => simp only [map_zero]
  | add => simp only [map_add, *]
  | smul => simp only [map_smul, *]

end

end OAI.Geometry.Skein.CylinderMovie
