module

public import OAI.DifferentialTopology.Frames
public import OAI.DifferentialTopology.Gluing

/-! Prescribing an orientation locally and gluing compatible orientations. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev FrameSign (X E : Type) [TopologicalSpace X] [SmoothRetract X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]:= X → (E→L[ℝ] Ambient X) → ℤˣ

def LocallyStable (P : FrameSign X E) (x : X) : Prop :=
 (∀(A:E→L[ℝ] Ambient X) (L:Ambient X→L[ℝ] E), TangentFrame x A L→∀p:E→L[ℝ] E, p.IsInvertible→
    P x (A ∘L p)=P x A * detSign p) ∧
 (∃A:X→(E→L[ℝ] Ambient X),∃L:X→(Ambient X→L[ℝ] E),
       ContinuousAt A x ∧ ContinuousAt L x ∧
       ∀ᶠu in 𝓝 x, TangentFrame u (A u) (L u) ∧ P u (A u)=P x (A x))

def Orientation.ofRead (P : FrameSign X E) (h :∀ x, LocallyStable P x) : Orientation X E where
 frameSign := P
 transformationRule {x _ _} v := fun {_} => (h x).1 _ _ v _
 localFrame x := (h x).2

variable {P : FrameSign X E} {x : X}

lemma locallyStable_of_differential {f : X → Y} (a : LocalDiffeoAt f x)
    (b : Orientation Y E)
    (h:∀ᶠu in 𝓝 x, ∀ A L, TangentFrame u A L → P u A=b.frameSign (f u) (differential f u ∘L A)):
    LocallyStable P x := by
 constructor
 · intro A L v p q
   rw [h.self_of_nhds _ _ v, h.self_of_nhds _ _ (v.rebase q),← b.transformationRule (v.forward a) q]
   rfl

 obtain ⟨p, q, u⟩ := has_chart x E (a.same.trans (b.height _))
 refine ⟨_, _, u.localDiffeoAt.smoothAt_inverseDifferential.continuousAt, u.smoothAt.differential_smooth.continuousAt,?_⟩
 filter_upwards [h, u.localDiffeoAt.near,
   b.orientation (l:=fun z=>differential p z ∘L inverseDifferential f z) (u.localDiffeoAt.coordinate.forward a)
    a.smoothAt.continuousAt (a.smoothAt.differential_smooth.continuousAt.clm_comp u.localDiffeoAt.smoothAt_inverseDifferential.continuousAt)
    ((u.localDiffeoAt.near.and a.near).mono fun _ d => d.1.coordinate.forward d.2)]
   with z i j k
 rw [i _ _ j.coordinate, h.self_of_nhds _ _ u.localDiffeoAt.coordinate]
 exact ⟨j.coordinate, k⟩

def Orientation.pull (b : Orientation Y E) (f : X → Y) (a :∀ x, LocalDiffeoAt f x) :
    Orientation X E :=
 ofRead (fun u A=>b.frameSign (f u) (differential f u ∘L A))
   fun x => locallyStable_of_differential (a x) b (Eventually.of_forall <| by simp)

lemma orientationSign_pull (b : Orientation Y E) (f : X → Y) (a :∀ x, LocalDiffeoAt f x) (x : X) :
     orientationSign (b.pull f a) b f x = 1 := Int.units_mul_self _

variable {b : Orientation X E} {c : Orientation Y E}

lemma InverseGerms.orientationSign_eq_inv {f : X → Y} {g : Y → X} (d : InverseGerms f g x) :
   orientationSign b c f x = orientationSign c b g (f x) := by
 have h := orientationSign_join b c b d.localDiffeoAt d.flip.localDiffeoAt
 rw[orientationSign_congrNear _ _ d.leftInverseNear, orientationSign_id] at h
 rw[←mul_one (orientationSign b c f x), h,←mul_assoc, Int.units_mul_self, one_mul]

lemma read_of_orientationSign_one {f : X → Y} (a : LocalDiffeoAt f x)
    (d : orientationSign b c f x = 1) {A L} (v : TangentFrame x A L) :
    c.frameSign (f x) (differential f x ∘L A)=b.frameSign x A:=by
 exact mul_left_cancel ((orientationSign_eq b c a v).symm.trans <| d.trans (Int.units_mul_self _).symm)

end DifferentialTopology
end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace OrientedGluing

variable {H : Type} [TopologicalSpace H]
         {b : Orientation X E} {c : Orientation Y E}
         {e : OpenPartialHomeomorph X H}
         {p : OpenPartialHomeomorph Y H}
         {r : X → Y → Prop}

variable (h : LocalRule b c e.source p.source r)
         (a : QuotientData e.source p.source r (⇑e) (⇑p))

section

include h a in
lemma separated_across_charts {Xv : X} {Yv : Y}
   (i : Xv ∈ e.source) (j : Yv ∈ p.source)
   (u : (𝓝 (e Xv) ⊓ 𝓝 (p Yv)).NeBot) : e Xv = p Yv := by
 let m := 𝓝 (e Xv) ⊓ 𝓝 (p Yv)
 have l : Tendsto (⇑e.symm) m (𝓝 Xv) :=
    (e.left_inv i ▸ (e.symm.continuousAt (e.map_source i)).tendsto).mono_left inf_le_left
 have k : Tendsto (⇑p.symm) m (𝓝 Yv) :=
    (p.left_inv j ▸ (p.symm.continuousAt (p.map_source j)).tendsto).mono_left inf_le_right
 by_contra ne
 have t: ∀ᶠz in m, ¬ r (e.symm z) (p.symm z):=(l.prodMk_nhds k).eventually
    (h.separated i j (mt (a.overlaps i j).mpr ne))
 obtain ⟨z, o, v, w⟩ := (t.and ((Eventually.filter_mono inf_le_left (e.open_target.eventually_mem (e.map_source i))).and
                   (Eventually.filter_mono inf_le_right (p.open_target.eventually_mem (p.map_source j))))).exists
 exact o ((a.overlaps (e.map_target v) (p.map_target w)).mp (by rw[e.right_inv v, p.right_inv w]))

omit [SmoothRetract X] in
lemma separated_within_chart [T2Space X] {x y : X} (i : x ∈ e.source) (j : y ∈ e.source)
   (u : (𝓝 (e x) ⊓ 𝓝 (e y)).NeBot) : e x = e y := by

  apply congrArg (⇑e)
  rw[← e.left_inv i,←e.left_inv j]
  exact tendsto_nhds_unique (l := (𝓝 (e x) ⊓ 𝓝 (e y)))
    ((e.symm.continuousAt (e.map_source i)).tendsto.mono_left inf_le_left)
    ((e.symm.continuousAt (e.map_source j)).tendsto.mono_left inf_le_right)

include h a in
lemma t2Space_gluing : T2Space H := by
 refine t2_iff_nhds.mpr ?_
 intro x y u
 rcases a.cover (mem_univ x) with ⟨_, i, rfl⟩|⟨_, i, rfl⟩ <;>
    rcases a.cover (mem_univ y) with ⟨_, j, rfl⟩|⟨_, j, rfl⟩
 · exact separated_within_chart i j u
 · exact separated_across_charts h a i j u
 · exact separated_across_charts h.flip a.flip i j u
 · exact separated_within_chart i j u
end

include h a
lemma transition {w : H} (m : w ∈ e.target) (n : w ∈ p.target) :
   LocalDiffeoAt (p.symm ∘ e) (e.symm w) ∧ orientationSign b c (p.symm ∘ e) (e.symm w) = 1 := by
 obtain ⟨f, i, t, j, k⟩ := h.transition (e.map_target m) (p.map_target n)
     ((a.overlaps (e.map_target m) (p.map_target n)).mp ((e.right_inv m).trans (p.right_inv n).symm))
 have s : p.symm∘e=ᶠ[𝓝 (e.symm w)] f:=by
   filter_upwards [e.open_source.eventually_mem (e.map_target m), k,
      i.smoothAt.continuousAt.eventually (p.open_source.eventually_mem (j.symm ▸ p.map_target n))] with z t r o
   rw[comp_apply, (a.overlaps t o).mpr r, p.left_inv o]
 exact ⟨i.congrNear s, (orientationSign_congrNear _ _ s).trans t⟩

abbrev germ (e : OpenPartialHomeomorph X H) : SmoothChart H := ⟨X, e.symm⟩

lemma compatible : (germ e).Compatible (germ p) :=
 fun _ m => (transition h a m.1 m.2).1.smoothAt

lemma exists_smooth_retract [CompactSpace H] :
  ∃ _ : SmoothRetract H, SmoothChart.IsSmooth (germ e) ∧ SmoothChart.IsSmooth (germ p) := by
 have := t2Space_gluing h a
 obtain ⟨g, u⟩ := SmoothChart.exists_compatible_retract {germ e, germ p}
    (fun w => by
      rcases a.cover (mem_univ w) with ⟨_, i, rfl⟩|⟨_, i, rfl⟩
      · exact ⟨_, Or.inl rfl, e.map_source i⟩
      · exact ⟨_, Or.inr rfl, p.map_source i⟩)
    (by
      rintro _ (rfl|j) _ (rfl|k)
      · apply SmoothChart.compatible_self
      · cases k; exact compatible h a
      · cases j; exact compatible h.flip a.flip
      cases j; cases k; apply SmoothChart.compatible_self)
 exact ⟨g, u _ (Or.inl rfl), u _ (Or.inr rfl)⟩

variable [SmoothRetract H]
variable (i : SmoothChart.IsSmooth (germ e)) (j : SmoothChart.IsSmooth (germ p))

include i in
omit a h in
lemma diffeoOn : DiffeoOn (⇑e) e.source :=
 ⟨fun x m => by
   have v := (i _ (e.map_source m)).flip.localDiffeoAt
   change LocalDiffeoAt (⇑e) (e.symm (e x)) at v
   rwa [e.left_inv m] at v, e.injOn⟩

include i j in
lemma exists_orientation : Nonempty (Orientation H E) := by
 classical
 let P : FrameSign H E := fun w A =>
    if w∈e.target then b.frameSign (e.symm w) (differential (⇑e.symm) w ∘L A)
    else c.frameSign (p.symm w) (differential (⇑p.symm) w ∘L A)
 refine ⟨Orientation.ofRead P (fun w =>?_)⟩
 by_cases d : w ∈ e.target
 · exact locallyStable_of_differential (f := e.symm) (i w d).localDiffeoAt b ((e.open_target.eventually_mem d).mono fun _ k _ _ _ => ite_eq_left k)
 obtain ⟨x, m, rfl⟩ : w ∈ p '' p.source := (a.cover (mem_univ w)).resolve_left <| by
    rintro ⟨y, n, l⟩
    exact d (l ▸ e.map_source n)
 refine locallyStable_of_differential (f := p.symm) (j _ (p.map_source m)).localDiffeoAt c ?_

 filter_upwards [p.open_target.eventually_mem (p.map_source m)] with z y A L v
 by_cases k : z ∈ e.target
 · refine (ite_eq_left k).trans ?_
   obtain ⟨o, u⟩ := transition h a k y
   rw [←read_of_orientationSign_one o u (v.forward (show LocalDiffeoAt (⇑e.symm) z from (i _ k).localDiffeoAt))]
   rw[comp_apply, e.right_inv k]
   congr 1
   have t:(p.symm∘e)∘e.symm=ᶠ[𝓝 z]p.symm:=(e.symm.eventually_left_inverse k).mono
         fun _ q => congrArg p.symm q
   rw [← ContinuousLinearMap.comp_assoc,
        ←differential_comp ((i _ k).smoothAt) o.smoothAt,
        differential_congrNear t]
 exact ite_eq_right k

omit a h

/-- Smooth oriented assembly given compact cores and a partial bijection. -/
theorem exists_oriented_gluing [Nonempty X] [Nonempty Y]
   {U K : Set X} {V L : Set Y}
   (inh : U.Nonempty)
   (o : IsOpen U) (p : IsOpen V) (m : K ⊆ U) (n : L ⊆ V)
   (g : IsCompact K) (l : IsCompact L)
   (loc : LocalRule b c U V r)
   (law : Overlap U V r)
   (west:∀x∈U,x∈K ∨ ∃y∈L, r x y)
   (east:∀y∈V,y∈L ∨ ∃x∈K, r x y):
   ∃ (H : Type) (_t : TopologicalSpace H) (_ : CompactSpace H) (_ : SmoothRetract H)
      (_ : Orientation H E) (s : X → H) (t : Y → H),
      QuotientData U V r s t ∧ DiffeoOn s U ∧ DiffeoOn t V := by
 obtain ⟨Z, s, t, k⟩ := exists_gluing inh law
 obtain ⟨_, w⟩ := exists_gluing_charts U V s t
 obtain ⟨e, rfl, rfl⟩ := k.exists_partialHomeomorph w loc o p
 obtain ⟨q, rfl, rfl⟩ := k.flip.exists_partialHomeomorph w.flip loc.flip p o

 have d := (g.image_of_continuousOn (e.continuousOn.mono m)).union
       (l.image_of_continuousOn (q.continuousOn.mono n))
 have f : e '' K ∪ q '' L = univ := univ_subset_iff.mp fun z _ => by
   rcases k.cover (mem_univ z) with ⟨x, i, rfl⟩|⟨y, j, rfl⟩
   · rcases west _ i with t|⟨_, u, v⟩
     · exact Or.inl (mem_image_of_mem _ t)
     exact Or.inr ⟨_, u, ((k.overlaps i (n u)).mpr v).symm⟩
   rcases east _ j with t|⟨_, u, v⟩
   · exact Or.inr (mem_image_of_mem _ t)
   exact Or.inl ⟨_, u, (k.overlaps (m u) j).mpr v⟩
 have := isCompact_univ_iff.mp (f ▸ d)
 obtain ⟨d', u, v⟩ := exists_smooth_retract loc k
 obtain ⟨b'⟩ := exists_orientation loc k u v
 exact ⟨Z, _, this, d', b', _, _, k, diffeoOn u, diffeoOn v⟩

end OrientedGluing

end DifferentialTopology

end

end

end OAI
