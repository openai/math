module

public import OAI.DifferentialTopology.Handles.CrossingRelations

/-! Transport data at intersections of two sheets. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X A B : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace A] [SmoothRetract A] [TopologicalSpace B] [SmoothRetract B]

lemma immersionAt_cancel {f : A → B} {g : B → X} {y : A} (b : SmoothAt f y) (c : SmoothAt g (f y))
  (a : ImmersionAt (g ∘ f) y) : ImmersionAt f y :=
    ⟨b, fun v i w => a.injectiveDifferential v i (by rw[differential_apply_comp b c, w, map_zero])⟩

variable {a : A} {b : B} {f : A → X} {g : B → X}

lemma immersionAt_snd_of_fst_zero {f : A → coordinatePlane×coordinatePlane}
  (s:ImmersionAt f a)(e:∀ᶠv in 𝓝 a,(f v).1=0):
  ImmersionAt (Prod.snd ∘ f) a :=
 immersionAt_cancel (s.smoothAt.thenComp (SmoothAt.snd _)) (g := fun t : coordinatePlane => (0, t))
    (by fun_prop) (s.congrNear (e.mono fun _ t => Prod.ext t.symm rfl))

lemma immersionAt_fst_of_snd_zero {f : A → coordinatePlane×coordinatePlane}
  (s:ImmersionAt f a)(e:∀ᶠv in 𝓝 a,(f v).2=0):
  ImmersionAt (Prod.fst ∘ f) a :=
 immersionAt_cancel (s.smoothAt.thenComp (SmoothAt.fst _)) (g := fun t : coordinatePlane => (t, 0))
    (by fun_prop) (s.congrNear (e.mono fun _ t => Prod.ext rfl t.symm))

lemma transverse_of_coordinate_planes {h : X → coordinatePlane×coordinatePlane}
 (s : ImmersionAt f a) (t : ImmersionAt g b) (e : f a = g b) (d : localDim a = 2) (p : localDim b = 2)
 (k : LocalDiffeoAt h (f a))
 (l:∀ᶠu in 𝓝 a,(h (f u)).1=0)
 (r:∀ᶠv in 𝓝 b,(h (g v)).2=0):
  TransverseAt f g a b := by
 obtain ⟨w, y⟩ := k.inverseGerms
 let j := h ∘ f
 let i := h ∘ g
 have u : LocalDiffeoAt (Prod.snd ∘ j) a :=
    (immersionAt_snd_of_fst_zero (s.join k.toImmersionAt) l).localDiffeoAt_of_dim_eq (d.trans (localDim_coordinatePlane _).symm)
 have v : LocalDiffeoAt (Prod.fst ∘ i) b :=
    (immersionAt_fst_of_snd_zero (t.join (e ▸ k.toImmersionAt)) r).localDiffeoAt_of_dim_eq (p.trans (localDim_coordinatePlane _).symm)
 let c := Prod.map (Prod.fst ∘ i) (Prod.snd ∘ j)
 have m : c (b, a) = h (f a) := Prod.ext (by change (h (g b)).1 = _; rw[e]) rfl
 have q := ((v.prodMap u).join (m.symm ▸ y.flip.localDiffeoAt)).axes.swap
 refine q.congrNear ?_ ?_

 · filter_upwards [l, s.smoothAt.continuousAt.eventually y.leftInverseNear] with x h₀ g₀
   exact g₀.symm.trans (congr_arg w
      (Prod.ext (by change (h _).1 = (h (g b)).1; rw[h₀,←e, l.self_of_nhds]) rfl))
 · filter_upwards [r, t.smoothAt.continuousAt.eventually (e ▸ y.leftInverseNear)] with x h₀ g₀
   exact g₀.symm.trans (congr_arg w
      (Prod.ext rfl (by change (h _).2 = (h (f a)).2; rw[h₀, e, r.self_of_nhds])))

variable {o : FingerChart X} {p : FingerMove X} {q : fingerCoordinates}
def sheetImage (o : FingerChart X) (Z : Set fingerCoordinates) : Set X := o.chart '' (o.domain ∩ Z)
omit [TopologicalSpace X] [SmoothRetract X] in lemma sheetImage_subset {Z : Set fingerCoordinates} :
   sheetImage o Z ⊆ o.image := image_mono inter_subset_left

lemma RegularFingerChart.mem_sheetImage_iff (i : RegularFingerChart o) {Z : Set fingerCoordinates}
   (e : q ∈ o.domain) : o.chart q ∈ sheetImage o Z ↔ q ∈ Z :=
 ⟨fun ⟨_, t, r⟩ => (i.diffeoOn.injOn t.1 e r) ▸ t.2,
   fun n => ⟨_, ⟨e, n⟩, rfl⟩⟩

/-- Equation of the moving sheet inside the finger chart. -/
lemma CreatesCrossing.displacedPanel_eq_image (t : CreatesCrossing o p)
   (m : RegularFingerChart o) : sheetImage o (displacedPanel p.height) = p.homeomorph '' sheetImage o movingPanel := by
 apply Subset.antisymm
 · rintro _ ⟨q, ⟨i, j⟩, rfl⟩
   exact ⟨_, ⟨(1, q.2), ⟨⟨m.containsUnitInterval one_mem_timeInterval, i.2⟩, ⟨rfl, j.2⟩⟩, rfl⟩,
     (t.displaces _ i.2).trans (congr_arg o.chart (Prod.ext j.1.symm rfl))⟩
 rintro _ ⟨_, ⟨⟨x, z⟩, ⟨i, j⟩, rfl⟩, rfl⟩
 obtain rfl : x = 1 := j.1
 exact ⟨(p.height z, z), ⟨⟨t.memInterval _, i.2⟩, ⟨rfl, j.2⟩⟩, (t.displaces _ i.2).symm⟩

theorem CreatesCrossing.transverse_crossing (k : CreatesCrossing o p) (m : RegularFingerChart o)
    (s : ImmersionAt f a) (t : ImmersionAt g b) (e : f a = g b) (d : localDim a = 2) (n : localDim b = 2)
    (red:∀ᶠu in 𝓝 a,f u∈sheetImage o fixedPanel)
    (blue:∀ᶠv in 𝓝 b,g v∈sheetImage o (displacedPanel p.height)):
    TransverseAt f g a b := by
 obtain ⟨⟨r, ⟨x, y⟩, z⟩, ⟨i, j⟩, l⟩ := red.self_of_nhds
 have h := (m.mem_sheetImage_iff i).mp (show _ ∈ sheetImage o (displacedPanel p.height) from
   l.symm ▸ e.symm ▸ blue.self_of_nhds)
 obtain rfl : r = 0 := j.1
 obtain rfl : y = 0 := j.2
 obtain rfl : z = 0 := h.2
 obtain ⟨q, w⟩ := (m.diffeoOn.localDiffeoAt _ i).inverseGerms
 have c : LocalDiffeoAt (crossingCoordinates p.height ∘ q) (f a) :=
    l ▸ w.flip.localDiffeoAt.join (w.leftInverse_apply.symm ▸ crossingCoordinates_localDiffeoAt 0 (k.smoothAt (longitudinalAxis x))
       (k.crossing x h.1.symm))

 have y:∀ᶠu in 𝓝 (f a),∀ {Z},u∈sheetImage o Z→q u∈Z:=by
   rw[←l]
   filter_upwards [w.inverseSmoothAt.continuousAt.eventually (w.leftInverse_apply.symm ▸ m.isOpen_domain.eventually_mem i),
         w.rightInverseNear] with u v r _ z
   exact (m.mem_sheetImage_iff v).1 ((show o.chart (q u) = u from r).symm ▸ z)
 exact transverse_of_coordinate_planes s t e d n c
    (((s.smoothAt.continuousAt.eventually y).and red).mono fun _ z => fixedPanel_iff_fst_zero.mpr (z.1 z.2))
    ((((t.smoothAt.continuousAt.tendsto.mono_right (show 𝓝 (g b) ≤ 𝓝 (f a) by rw[e])).eventually y).and blue).mono fun _ z => displacedPanel_iff_snd_zero.mpr (z.1 z.2))

end DifferentialTopology.Handles

end

end

end OAI
