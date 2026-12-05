module

public import OAI.DifferentialTopology.Frames
public import OAI.DifferentialTopology.InducedOrientations
public import OAI.DifferentialTopology.Embeddings
public import OAI.DifferentialTopology.ChartCompatibleRetracts

namespace OAI

@[expose] public section

/-! Smooth oriented assembly from two open domains (with compact cores). Part I: sets, topology. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace OrientedGluing

structure LocalRule (b : Orientation X E) (c : Orientation Y E) (U : Set X) (V : Set Y)
    (r : X → Y → Prop) : Prop where
  transition : ∀ ⦃x y⦄, x ∈ U → y ∈ V → r x y →
       ∃ f : X → Y, LocalDiffeoAt f x ∧ orientationSign b c f x=1 ∧ f x=y ∧ ∀ᶠ u in 𝓝 x, r u (f u)
  separated : ∀ ⦃x y⦄, x ∈ U → y ∈ V → ¬ r x y → ∀ᶠ u in 𝓝 (x,y), ¬ r u.1 u.2

variable {b : Orientation X E} {c : Orientation Y E}
         {U K : Set X} {V L : Set Y} {r : X → Y → Prop}

lemma LocalRule.flip (h : LocalRule b c U V r) :
    LocalRule c b V U (fun y x => r x y) where
 transition {y x} j i u := by
   obtain ⟨f, a, t, d, w⟩ := h.transition i j u
   subst y
   obtain ⟨g, q⟩ := a.inverseGerms
   have e := orientationSign_join b c b a q.flip.localDiffeoAt
   rw [orientationSign_congrNear _ _ q.leftInverseNear, orientationSign_id, t, one_mul] at e
   refine ⟨g, q.flip.localDiffeoAt, e.symm, q.leftInverse_apply,?_⟩
   filter_upwards [q.rightInverseNear, q.inverseSmoothAt.continuousAt.tendsto.eventually (q.leftInverse_apply.symm ▸ w)]
     with y t w
   rwa [show f (g y) = y from t] at w
 separated {y x} i j n :=
    (continuousAt_snd.prodMk_nhds continuousAt_fst).eventually (h.separated j i n)

structure Overlap (U : Set X) (V : Set Y) (r : X → Y → Prop) : Prop where
 uniqueRight : ∀ ⦃x y z⦄, x ∈ U → y ∈ V → z ∈ V → r x y → r x z → y = z
 uniqueLeft : ∀ ⦃x y z⦄, x ∈ U → y ∈ V → z ∈ U → r x y → r z y → x = z

variable {H : Type} {s : X → H} {t : Y → H}

/-- Gluing the two underlying spaces. -/
structure QuotientData (U : Set X) (V : Set Y) (r : X → Y → Prop) (s : X → H) (t : Y → H) : Prop where
 injOnLeft : InjOn s U
 injOnRight : InjOn t V
 cover : univ ⊆ s '' U ∪ t '' V
 overlaps : ∀ ⦃x y⦄, x ∈ U → y ∈ V → (s x = t y ↔ r x y)

section
omit [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

lemma QuotientData.flip (n : QuotientData U V r s t) :
   QuotientData V U (fun y x => r x y) t s :=
 ⟨n.injOnRight, n.injOnLeft, by rw[union_comm]; exact n.cover, fun _ _ i j => eq_comm.trans (n.overlaps j i)⟩

lemma exists_gluing (u : U.Nonempty) (g : Overlap U V r) :
   ∃ (H : Type) (s : X → H) (t : Y → H), QuotientData U V r s t := by
 let rel : (U ⊕ V) → (U ⊕ V) → Prop
    | .inl x, .inl y => x = y
    | .inr x, .inr y => x = y
    | .inl x, .inr y => r x y
    | .inr y, .inl x => r x y
 have eqv : Equivalence rel := {
   refl i := by cases i <;> rfl
   symm {i j} h := by cases i <;> cases j <;> first | exact h| exact Eq.symm h
   trans {i j l} h k := by
      cases i <;> cases j <;> cases l <;> dsimp only [rel] at *
      all_goals try subst_vars
      all_goals first | exact h | exact k | rfl | skip
      · rename_i x y z; exact Subtype.ext (g.uniqueLeft x.prop y.prop z.prop h k)
      · rename_i x y z; exact Subtype.ext (g.uniqueRight y.prop x.prop z.prop h k)
 }
 let S : Setoid _ := ⟨_, eqv⟩
 classical
 let b := Quotient.mk S (.inl ⟨u.choose, u.choose_spec⟩)
 let f (x : X) := if hx : x ∈ U then Quotient.mk S (.inl ⟨x, hx⟩) else b
 let g (y : Y) := if hy : y ∈ V then Quotient.mk S (.inr ⟨y, hy⟩) else b
 refine ⟨_, f, g,?_,?_,?_,?_⟩
 · intro x i y j h; simp only [f, dite_eq_left i, dite_eq_left j] at h
   exact congrArg Subtype.val (show (⟨x, i⟩ : U) =⟨y, j⟩ from Quotient.exact h)
 · intro x i y j h; simp only [g, dite_eq_left i, dite_eq_left j] at h
   exact congrArg Subtype.val (show (⟨x, i⟩ : V) =⟨y, j⟩ from Quotient.exact h)
 · rintro ⟨x|y⟩ -
   · exact Or.inl ⟨x, x.prop, dite_eq_left _⟩
   · exact Or.inr ⟨y, y.prop, dite_eq_left _⟩
 intro x y i j
 simp only [f, g, dite_eq_left i, dite_eq_left j]
 exact ⟨fun e => Quotient.exact e, fun h => Quotient.sound h⟩

end

def HasFinalTopology [TopologicalSpace H] (U : Set X) (V : Set Y) (s : X → H)
    (t : Y → H) :=∀ N : Set H, IsOpen N ↔
   ((∀x∈U, s x ∈ N → ∀ᶠu in 𝓝 x,s u∈N) ∧ (∀y∈V, t y ∈ N → ∀ᶠu in 𝓝 y,t u∈N))

omit [SmoothRetract X] [SmoothRetract Y] in
lemma exists_gluing_charts (U : Set X) (V : Set Y) (s : X → H) (t : Y → H) :
    ∃ _h : TopologicalSpace H, HasFinalTopology (U := U) (V := V) (s := s) (t := t) := by

  refine ⟨{
    IsOpen N := (∀x∈U, s x ∈ N → ∀ᶠu in 𝓝 x,s u∈N) ∧
        (∀y∈V, t y ∈ N → ∀ᶠu in 𝓝 y,t u∈N)
    isOpen_univ := by simp
    isOpen_inter := fun _ _ a b => ⟨fun _ i j => (a.1 _ i j.1).and (b.1 _ i j.2),
         fun _ i j => (a.2 _ i j.1).and (b.2 _ i j.2)⟩
    isOpen_sUnion := fun _ o =>
       ⟨fun x i ⟨G, h, t⟩ => ((o _ h).1 x i t).mono fun _ k => ⟨G, h, k⟩,
        fun x i ⟨G, h, t⟩ => ((o _ h).2 x i t).mono fun _ k => ⟨G, h, k⟩⟩
  }, fun _ => Iff.rfl⟩

variable [TopologicalSpace H]

omit [SmoothRetract X] [SmoothRetract Y] in
lemma HasFinalTopology.flip (h : HasFinalTopology U V s t) : HasFinalTopology V U t s :=
   fun N => (h N).trans and_comm

lemma QuotientData.exists_partialHomeomorph [Nonempty X]
   (a : QuotientData U V r s t) (mapp : HasFinalTopology U V s t) (h : LocalRule b c U V r)
   (o : IsOpen U) (p : IsOpen V) :∃ e : OpenPartialHomeomorph X H, e.source = U ∧ ⇑e = s := by
 have c : ContinuousOn s U := fun x i => ContinuousAt.continuousWithinAt <| show ContinuousAt s x from by
   intro N n
   obtain ⟨W, w, f, j⟩ := _root_.mem_nhds_iff.mp n
   exact (((mapp W).mp f).1 x i j).mono fun z m => w m
 refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (a.injOnLeft.toPartialEquiv s U) c ?_ o, rfl, rfl⟩
 intro S d
 change IsOpen ((s ∘ (Subtype.val : U → X)) '' S)
 erw [Set.image_comp]
 let W := (Subtype.val : U → X) '' S
 have m : IsOpen W := o.isOpenMap_subtype_val _ d
 have l : W ⊆ U := by rintro _ ⟨u, _, rfl⟩; exact u.prop
 refine (mapp _).mpr ⟨?_,?_⟩
 · rintro x i ⟨y, u, e⟩
   exact (m.eventually_mem (a.injOnLeft (l u) i e ▸ u)).mono fun _ j => mem_image_of_mem _ j
 rintro y i ⟨x, u, e⟩
 obtain ⟨f, j, _, t', r⟩ := h.flip.transition i (l u) ((a.overlaps (l u) i).mp e)
 filter_upwards [r, j.smoothAt.continuousAt.eventually (m.eventually_mem (t'.symm ▸ u)), p.eventually_mem i] with z n k t
 exact ⟨_, k, (a.overlaps (l k) t).mpr n⟩

end OrientedGluing

end DifferentialTopology

end

end

end OAI
