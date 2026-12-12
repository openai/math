import Mathlib.Topology.TietzeExtension

/-!
For compact Hausdorff spaces, a cover by two images with a prescribed overlap gives a pushout. The
resulting space is unique up to a homeomorphism respecting both maps.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y Z W : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
 [TopologicalSpace Z]
 [TopologicalSpace W]

/-- A continuous injection is an embedding when its source is compact and target Hausdorff. -/
structure ContinuousInjection (f : X → Y) : Prop where
  continuous : Continuous f
  inj : Injective f

namespace ContinuousInjection

variable {f : X → Y} {g : Y → Z}

lemma join (p : ContinuousInjection f) (q : ContinuousInjection g) : ContinuousInjection (g ∘ f) :=
  ⟨q.continuous.comp p.continuous, q.inj.comp p.inj⟩

lemma comp (q : ContinuousInjection g) (p : ContinuousInjection f) :
    ContinuousInjection (g ∘ f) := p.join q

lemma id (X : Type) [TopologicalSpace X] : ContinuousInjection (id : X → _) :=
  ⟨continuous_id, fun _ _ h => h⟩

lemma of_homeomorph (e : X ≃ₜ Y) : ContinuousInjection ⇑e := ⟨e.continuous, e.injective⟩

lemma isClosedEmbedding [CompactSpace X] [T2Space Y] (p : ContinuousInjection f) :
    IsClosedEmbedding f :=
  p.continuous.isClosedEmbedding p.inj

lemma apply_eq_iff {x y : X} (p : ContinuousInjection f) : f x = f y ↔ x = y := p.inj.eq_iff

lemma subtype (K : Set X) : ContinuousInjection ((↑) : ↥K → X) :=
  ⟨continuous_subtype_val, Subtype.val_injective⟩

lemma prod {t : Z → W} (p : ContinuousInjection f) (q : ContinuousInjection t) :
    ContinuousInjection (Prod.map f t) :=
  ⟨p.continuous.prodMap q.continuous, p.inj.prodMap q.inj⟩

lemma prod_const (p : ContinuousInjection f) (z : Z) : ContinuousInjection (fun x => (f x, z)) :=
  ⟨p.continuous.prodMk continuous_const, fun _ _ h => p.inj (congr_arg Prod.fst h)⟩

lemma const_prod (p : ContinuousInjection f) (z : Z) : ContinuousInjection (fun x => (z, f x)) :=
  ⟨continuous_const.prodMk p.continuous, fun _ _ h => p.inj (congr_arg Prod.snd h)⟩

lemma codRestrict {K : Set Y} (p : ContinuousInjection f) (h : ∀ x, f x ∈ K) :
    ContinuousInjection (fun x => (⟨f x, h x⟩ : K)) :=
  ⟨p.continuous.subtype_mk _, fun _ _ e => p.inj (congr_arg Subtype.val e)⟩

lemma exists_homeomorph [CompactSpace X] [T2Space Y] (p : ContinuousInjection f)
    (s : Surjective f) :
    ∃ e : X ≃ₜ Y, ⇑e = f :=
  ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨p.inj, s⟩) p.continuous, rfl⟩

end ContinuousInjection

structure CompactHausdorff where
  space : Type
  topology : TopologicalSpace space
  compact : CompactSpace space
  hausdorff : T2Space space

instance : CoeSort CompactHausdorff Type := ⟨CompactHausdorff.space⟩
attribute [instance] CompactHausdorff.topology CompactHausdorff.compact CompactHausdorff.hausdorff

def toCompactHausdorff (X : Type) [t : TopologicalSpace X] [k : CompactSpace X] [s : T2Space X] :
    CompactHausdorff :=
  ⟨X, t, k, s⟩

variable {f : X → Y} {g : X → Z} [CompactSpace X] [T2Space Y]

lemma factor_continuous (hf : Continuous f) (sf : Surjective f) (hg : Continuous g)
    (d : ∀ x y, f x = f y → g x = g y) :
    ∃ t : Y → Z, Continuous t ∧ ∀ x, t (f x) = g x := by
  choose a b using (fun y => sf y)
  have e : g ∘ a ∘ f = g := funext fun x => d _ _ (b (f x))
  refine ⟨g ∘ a, (hf.isClosedMap.isQuotientMap hf sf).continuous_iff.mpr ?_, congrFun e⟩
  rwa [Function.comp_assoc, e]

lemma descends_to_continuousInjection (hf : Continuous f) (sf : Surjective f) (hg : Continuous g)
    (d : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ t : Y → Z, ContinuousInjection t ∧ ∀ x, t (f x) = g x := by
  obtain ⟨t, ct, e⟩ := factor_continuous hf sf hg fun x y => (d x y).mp
  refine ⟨t, ⟨ct, ?_⟩, e⟩
  intro x y h
  obtain ⟨u, rfl⟩ := sf x
  obtain ⟨v, rfl⟩ := sf y
  rw [e, e] at h
  exact (d _ _).mpr h

lemma homeomorph_of_same_fibers [CompactSpace Y] [T2Space Z]
    (hf : Continuous f) (sf : Surjective f) (hg : Continuous g) (sg : Surjective g)
    (d : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ t : Y ≃ₜ Z, ∀ x, t (f x) = g x := by
  obtain ⟨t, p, e⟩ := descends_to_continuousInjection hf sf hg d
  obtain ⟨q, rfl⟩ := p.exists_homeomorph (fun z => by
    obtain ⟨x, rfl⟩ := sg z
    exact ⟨_, e x⟩)
  exact ⟨q, e⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y Z W L : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
 [TopologicalSpace Z]
 [TopologicalSpace W]
 [TopologicalSpace L]

def ExactOverlap {K : Type} (k : K → X) (l : K → Y) (i : X → W) (j : Y → W) : Prop :=
  ∀ x y, i x = j y ↔ ∃ z, k z = x ∧ l z = y

def CoversByImages (i : X → W) (j : Y → W) := ∀ w, w ∈ range i ∨ w ∈ range j

structure GluingDiagram (k : L → X) (l : L → Y) (i : X → W) (j : Y → W) : Prop where
  left_inj : ContinuousInjection i
  right_inj : ContinuousInjection j
  intersection : ExactOverlap k l i j

/-- The two images cover the space and overlap exactly along the prescribed relation. -/
structure PushoutDiagram (k : L → X) (l : L → Y) (i : X → W) (j : Y → W) : Prop
    extends GluingDiagram k l i j where
  overlap_left_inj : ContinuousInjection k
  overlap_right_inj : ContinuousInjection l
  cover : CoversByImages i j

variable {k : L → X} {l : L → Y} {i : X → W} {j : Y → W} {p : X → Z} {q : Y → Z}

omit [TopologicalSpace L] [TopologicalSpace X] [TopologicalSpace Y]
 [TopologicalSpace W] [TopologicalSpace Z] in
lemma ExactOverlap.swap (h : ExactOverlap k l i j) : ExactOverlap l k j i := fun y x =>
  eq_comm.trans ((h x y).trans (exists_congr (fun _ => and_comm)))

omit [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] in
lemma CoversByImages.swap (h : CoversByImages i j) : CoversByImages j i := fun w => (h w).symm

omit [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] in
lemma CoversByImages.surj (h : CoversByImages i j) : Surjective (Sum.elim i j) := by
  intro w
  rcases h w with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact ⟨.inl x, rfl⟩
  · exact ⟨.inr y, rfl⟩

namespace GluingDiagram
omit [TopologicalSpace L]

lemma swap (a : GluingDiagram k l i j) : GluingDiagram l k j i :=
  ⟨a.right_inj, a.left_inj, a.intersection.swap⟩

lemma comm_apply (a : GluingDiagram k l i j) (z) : i (k z) = j (l z) :=
  (a.intersection _ _).mpr ⟨z, rfl, rfl⟩

lemma comp {h : W → Z} (a : GluingDiagram k l i j) (e : ContinuousInjection h) :
    GluingDiagram k l (h ∘ i) (h ∘ j) :=
  ⟨a.left_inj.join e, a.right_inj.join e, fun x y => e.apply_eq_iff.trans (a.intersection x y)⟩

lemma cont (a : GluingDiagram k l i j) : Continuous (Sum.elim i j) :=
  a.left_inj.continuous.sumElim a.right_inj.continuous

lemma ker (a : GluingDiagram k l i j) (b : GluingDiagram k l p q) : ∀ x y,
    (Sum.elim i j x = Sum.elim i j y ↔ Sum.elim p q x = Sum.elim p q y)
  | .inl _, .inl _ => a.left_inj.apply_eq_iff.trans b.left_inj.apply_eq_iff.symm
  | .inr _, .inr _ => a.right_inj.apply_eq_iff.trans b.right_inj.apply_eq_iff.symm
  | .inl u, .inr v => (a.intersection u v).trans (b.intersection u v).symm
  | .inr v, .inl u => (a.swap.intersection v u).trans (b.swap.intersection v u).symm

end GluingDiagram

namespace PushoutDiagram

lemma swap (a : PushoutDiagram k l i j) : PushoutDiagram l k j i :=
  ⟨a.toGluingDiagram.swap, a.overlap_right_inj, a.overlap_left_inj, a.cover.swap⟩

lemma comm_apply (a : PushoutDiagram k l i j) (z) : i (k z) = j (l z) :=
  a.toGluingDiagram.comm_apply z

variable [CompactSpace X] [CompactSpace Y] [T2Space W]

lemma paste (a : PushoutDiagram k l i j) (s : Continuous p) (t : Continuous q)
    (e : ∀ z, p (k z) = q (l z)) :
    ∃ h, Continuous h ∧ (∀ x, h (i x) = p x) ∧ ∀ y, h (j y) = q y := by
  have step : ∀ x y,
      Sum.elim i j x = Sum.elim i j y → Sum.elim p q x = Sum.elim p q y := by
    rintro (x|x) (y|y) h
    · exact congr_arg p (a.left_inj.inj h)
    · obtain ⟨z, rfl, rfl⟩ := (a.intersection x y).mp h
      exact e z
    · obtain ⟨z, rfl, rfl⟩ := (a.swap.intersection x y).mp h
      exact (e z).symm
    · exact congr_arg q (a.right_inj.inj h)
  obtain ⟨h, d, v⟩ := factor_continuous a.toGluingDiagram.cont a.cover.surj (s.sumElim t) step
  exact ⟨h, d, fun x => v (.inl x), fun y => v (.inr y)⟩

lemma into (a : PushoutDiagram k l i j) (b : GluingDiagram k l p q) :
    ∃ h, ContinuousInjection h ∧ (∀ x, h (i x) = p x) ∧ ∀ y, h (j y) = q y := by
  obtain ⟨h, d, v⟩ :=
    descends_to_continuousInjection a.toGluingDiagram.cont a.cover.surj b.cont
      (a.toGluingDiagram.ker b)
  exact ⟨h, d, fun x => v (.inl x), fun y => v (.inr y)⟩

lemma compare [T2Space Z] [CompactSpace W] (a : PushoutDiagram k l i j)
    (b : PushoutDiagram k l p q) :
    ∃ h : W ≃ₜ Z, (∀ x, h (i x) = p x) ∧ ∀ y, h (j y) = q y := by
  obtain ⟨h, v⟩ := homeomorph_of_same_fibers a.toGluingDiagram.cont a.cover.surj
    b.toGluingDiagram.cont b.cover.surj (a.toGluingDiagram.ker b.toGluingDiagram)
  exact ⟨h, fun x => v (.inl x), fun y => v (.inr y)⟩

end PushoutDiagram

namespace PushoutDiagram
variable {A B C : Type}
 [TopologicalSpace A]
 [TopologicalSpace B]
 [TopologicalSpace C]

-- Reindex both pieces and their overlap.
lemma transport {a : C → A} {b : C → B}
    (h : PushoutDiagram k l i j) (x : A ≃ₜ X) (y : B ≃ₜ Y) (z : C ≃ₜ L)
    (ac : ∀ u, x (a u) = k (z u)) (bc : ∀ u, y (b u) = l (z u)) :
    PushoutDiagram a b (i ∘ x) (j ∘ y) := by
  have aa : a = x.symm ∘ k ∘ z := funext fun u => by simp [← ac]
  have bb : b = y.symm ∘ l ∘ z := funext fun u => by simp [← bc]
  refine ⟨⟨(ContinuousInjection.of_homeomorph x).join h.left_inj,
        (ContinuousInjection.of_homeomorph y).join h.right_inj, fun u v => ?_⟩, ?_, ?_, fun w => ?_⟩
  · refine (h.intersection (x u) (y v)).trans ⟨?_, ?_⟩
    · rintro ⟨t, ht, it⟩
      obtain ⟨s, rfl⟩ := z.surjective t
      exact ⟨s, x.injective ((ac s).trans ht), y.injective ((bc s).trans it)⟩
    · rintro ⟨s, rfl, rfl⟩
      exact ⟨z s, (ac s).symm, (bc s).symm⟩
  · rw [aa]; exact (ContinuousInjection.of_homeomorph x.symm).comp ((ContinuousInjection.of_homeomorph z).join h.overlap_left_inj)
  · rw [bb]; exact (ContinuousInjection.of_homeomorph y.symm).comp ((ContinuousInjection.of_homeomorph z).join h.overlap_right_inj)
  · rcases h.cover w with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact .inl ⟨x.symm u, by simp⟩
    · exact .inr ⟨y.symm v, by simp⟩

lemma prod_id (h : PushoutDiagram k l i j) (C : Type) [TopologicalSpace C] :
    PushoutDiagram (Prod.map k (id (α := C))) (Prod.map l id) (Prod.map i id) (Prod.map j id) := by
  refine ⟨⟨h.left_inj.prod (.id _), h.right_inj.prod (.id _), ?_⟩, h.overlap_left_inj.prod (.id _),
    h.overlap_right_inj.prod (.id _), fun (w, u) => ?_⟩
  · intro ⟨x, s⟩ ⟨y, t⟩
    simp only [Prod.map, id_eq, Prod.mk.injEq]
    rw [h.intersection]
    constructor
    · rintro ⟨⟨a, rfl, rfl⟩, rfl⟩
      exact ⟨(a, s), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact ⟨⟨a, rfl, rfl⟩, rfl⟩
  · rcases h.cover w with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact .inl ⟨(x, u), rfl⟩
    · exact .inr ⟨(y, u), rfl⟩

lemma id (a : ContinuousInjection k) : PushoutDiagram k id id k := by
  refine ⟨⟨.id _, a, ?_⟩, a, .id _, fun w => .inl ⟨w, rfl⟩⟩
  intro u v
  simp [eq_comm]

end PushoutDiagram

end

end OAI.Geometry.DifferentialTopology.Surgery
