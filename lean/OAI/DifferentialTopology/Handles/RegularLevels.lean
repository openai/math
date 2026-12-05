module

public import OAI.DifferentialTopology.Handles.LevelTranslation
public import OAI.DifferentialTopology.Handles.SortHandles
public import OAI.DifferentialTopology.RetractionGerms

/-! Smooth structure and tangent spaces of regular level sets. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

section
variable {K : Set X} [SmoothRetract ↥K]
 {g : Y → K} {y : Y}

/-- Detect smoothness with immersed subtype. -/
lemma smooth_of_subtype_val
   (i : ImmersionAt (Subtype.val : K → X) (g y))
   (h : SmoothAt (Subtype.val ∘ g) y) :
 SmoothAt g y := by
 obtain ⟨p, q⟩ := i.exists_leftInverseGerm
 refine (h.thenComp q.inverseSmoothAt).congrOfEqOnNhd ?_
 exact (q.leftInverseNear.comp_tendsto ((IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr h.continuousAt.tendsto)
   : Tendsto g _ _)).symm

lemma immersion_of_subtype_val (i : ImmersionAt (Subtype.val : K → X) (g y))
    (h : ImmersionAt (Subtype.val ∘ g) y) :
    ImmersionAt g y :=
 let d := smooth_of_subtype_val i h.smoothAt
 ⟨d, fun v m e => h.injectiveDifferential _ m (by rw [differential_apply_comp d i.smoothAt, e, map_zero])⟩
end

open Classical in
lemma exists_smooth_retract_on_level {K : Set X} {p : X → X}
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
     smoothProjection := fun x => by
       have : Nonempty X := ⟨x.val⟩
       have s := ((SmoothAt.smooth_retract x.val).thenComp (by rw [SmoothRetract.retract_embed]; exact a _ x.prop)).thenComp (SmoothAt.smooth_embed _)
       refine smoothAt_iff.mp (s.congrOfEqOnNhd ?_)
       filter_upwards [(DifferentialTopology.tendsto_retract x.val).eventually (m _ x.prop)] with z e
       simp [w, e] }

 use g
 intro x
 let := g
 have : Nonempty K := ⟨x⟩
 have h : LeftInverseGerm Subtype.val (retract (X :=↥K) ∘ embed (X := X)) x :=
   ⟨SmoothAt.of_embed (SmoothAt.smooth_embed x),
     (SmoothAt.smooth_embed x.val).thenComp (SmoothAt.smooth_retract x),
     .of_eq (funext fun y => SmoothRetract.retract_embed y)⟩
 exact h.immersionAt

class MorseData (f : X → ℝ) : Prop where
  morsePresentation : MorsePresentation f
  sublevelChart : OpenSublevelChart f
  dimension : HasDimension X 5

class RegularLevel (f : X → ℝ) (s : ℝ) : Prop where
  regular : RegularValue f s

variable {f : X → ℝ} {s t : ℝ} [h : MorseData f]

lemma levelSet_compact (f : X → ℝ) (s : ℝ) [p : MorseData f] :
    IsCompact (levelSet f s) :=
  (p.sublevelChart s).of_isClosed_subset (isClosed_eq p.morsePresentation.cont continuous_const)
      (fun _ x => (show _ = _ from x).le)

lemma levelBand_compact (f : X → ℝ) (s t : ℝ) [p : MorseData f] :
     IsCompact (levelBand f s t) :=
  (p.sublevelChart t).of_isClosed_subset (isClosed_Icc.preimage p.morsePresentation.cont)
      (fun _ x => x.2)

namespace Levels
scoped instance (f : X → ℝ) (s : ℝ) [MorseData f] : CompactSpace (levelSet f s) :=
  isCompact_iff_compactSpace.mp (levelSet_compact _ _)
scoped instance (f : X → ℝ) (s t : ℝ) [MorseData f] : CompactSpace (levelBand f s t) :=
  isCompact_iff_compactSpace.mp (levelBand_compact _ _ _)
end Levels

open scoped Levels

variable [q : RegularLevel f s]

lemma immersionAt_levelSet :
    ∃ _ : SmoothRetract ↥(levelSet f s), ∀ x : levelSet f s, ImmersionAt Subtype.val x := by
 obtain ⟨u, p⟩ := exists_transverse_flow h.morsePresentation.smoothAt (levelSet_compact f s)
         fun x m => q.regular x m
 let j (x) := (s - f x, x)
 have b (x) (m : x ∈ levelSet f s) : j x = (0, x) := by
   simp [j, show f x = s from m]
 have a (x) : SmoothAt j x := by unfold j; have := h.morsePresentation.smoothAt x; fun_prop
 apply exists_smooth_retract_on_level (p := u ∘ j)
 · exact fun x m => (a x).thenComp ((b x m).symm ▸ (p x m).smoothAt)
 · exact fun x m => (congr_arg _ (b x m)).trans (p x m).initial.eq_of_nhds
 · intro x m
   filter_upwards [(a x).continuousAt.eventually
       ((b x m).symm ▸ (p x m).shiftsLevel : f ∘ u =ᶠ[𝓝 _] _)] with y i
   exact i.trans (sub_add_cancel s (f y))

namespace Levels
scoped instance : SmoothRetract ↥(levelSet f s) := immersionAt_levelSet.choose
end Levels

lemma levelSet_immersionAt (x : levelSet f s) : ImmersionAt Subtype.val x :=
 immersionAt_levelSet.choose_spec x

open Classical in
def toSubtypeOrDefault (K : Set X) [d : Nonempty K] (x : X) : K :=
   if p : x ∈ K then ⟨x, p⟩ else d.some

omit [TopologicalSpace X] [SmoothRetract X] in
@[simp] lemma toSubtypeOrDefault_at {K : Set X} [Nonempty K] (x : K) :
   toSubtypeOrDefault K x.val = x := dite_eq_left x.prop

omit [TopologicalSpace X] [SmoothRetract X] in
lemma toSubtypeOrDefault_eq {K : Set X} [Nonempty K] {x : X} (d : x ∈ K) :
    (toSubtypeOrDefault K x).val = x := congr_arg Subtype.val (dite_eq_left d)

open Classical in
lemma levelSet_size (x : levelSet f s) {l : X → Y}
   (p : LocalDiffeoAt (fun u => (f u, l u)) x.val) :
   localDim x = localDim (l x.val) := by
 have : Nonempty (levelSet f s) := ⟨x⟩
 obtain ⟨r, b⟩ := p.inverseGerms
 let j y := toSubtypeOrDefault (levelSet f s) (r (s, y))
 have e : (f x.val, l x.val) = (s, l x.val) := Prod.ext x.prop rfl
 have v : Tendsto (fun y => (s, y)) (𝓝 (l x.val)) (𝓝 (f x.val, l x.val)) :=
     e.symm ▸ continuousAt_const.tendsto.prodMk_nhds continuousAt_id
 have i := v.eventually b.rightInverseNear
 have z : Subtype.val ∘ j =ᶠ[𝓝 (l x.val)] fun y => r (s,y) :=
     i.mono fun y w => toSubtypeOrDefault_eq (congr_arg Prod.fst w)
 have a : InverseGerms (l ∘ Subtype.val) j x :=
   { smoothAt := (levelSet_immersionAt x).smoothAt.thenComp (p.smoothAt.thenComp (SmoothAt.snd _))
     inverseSmoothAt := smooth_of_subtype_val (levelSet_immersionAt _) ((SmoothAt.right (e ▸ b.inverseSmoothAt)).congrOfEqOnNhd z)
     leftInverseNear := by
       filter_upwards [continuous_subtype_val.continuousAt.eventually b.leftInverseNear] with y w
       have d : (s, l y.val) = (f y.val, l y.val) := Prod.ext y.prop.symm rfl
       exact (congr_arg _ ((congr_arg r d).trans (show _ = y.val from w))).trans (toSubtypeOrDefault_at (K := levelSet f s) y)
     rightInverseNear := z.and i |>.mono fun _ w =>
         (congr_arg l w.1).trans (congr_arg Prod.snd w.2) }
 exact a.localDiffeoAt.same

lemma levelSet_height : HasDimension ↥(levelSet f s) 4 := by
 intro x
 obtain ⟨l, p⟩ := (q.regular _ x.prop).slice (h.morsePresentation.smoothAt _)
 have a := p.same
 rw [h.dimension _, localDim_split, localDim_eq_finrank, finrank_self] at a
 rw [levelSet_size x p]; exact Nat.add_left_cancel (n := 1) a.symm

end DifferentialTopology.Handles

end

end

end OAI
