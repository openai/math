import OAI.Geometry.ExoticSphere.Disk.BoundaryMatchings
import OAI.Geometry.Skein.SignedDisk.WebSector.DotSites

/-!
Marked diagrams realize web colorings compatibly with both gluing operations.
-/

/-! ## Marked webs -/

namespace OAI.Geometry.Skein.SignedDisk.WebSector.Realization

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open ExoticSphere.Disk.Matching
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram Lee.Diagram.Position
open BoundaryWord (SymmetricGroupThree)

variable {I J X Y : Type}
variable {a b c d e f : BoundaryDegree}

def colorData (x : Web a b) (n : I → DotSite x) : ExoticSphere.Disk.Matching.Coloring I where
  color := x.BinaryColoring
  west := leftBoundary
  east := rightBoundary
  mark i s := (n i).read s

lemma width (x : Web a b) (n : I → DotSite x) :
    (colorData x n).Width a.size b.size :=
  ⟨leftBoundary_length, rightBoundary_length⟩

lemma circleFree (x : Web a b) (n : I → DotSite x) :
    (colorData x n).InjectiveBoundary ↔ CircleFree x :=
  ⟨fun h _ _ e => let q := (WebSector.aligned_iff _ _).mp e; h q.1 q.2,
   fun h _ _ l r => h ((WebSector.aligned_iff _ _).mpr ⟨l, r⟩)⟩

/-! ## Stem comparison -/

private lemma check_iff (s : Pairing I) (G : Type) [Group G] :
    s.Check G ↔ PreservesAlternation G s.west s.east := by
  have eq (b : Bool) (l : List G) : Pairing.alternatingProduct b l = alternatingProd b l := by
    induction l generalizing b with
    | nil => rfl
    | cons _ _ ih => rw [Pairing.alternatingProduct, alternatingProd, ih]
  simp only [Pairing.Check, eq, PreservesAlternation]

section
variable [Fintype X] [BEq X] [LawfulBEq X]

private lemma weightSum_all (p : X → ℤ) (l : List X) :
    weightSum p l = ∑ x, (l.count x : ℤ) * p x := by
  classical
  induction l with
  | nil => simp [weightSum]
  | cons x l ih =>
    change p x + weightSum p l = _
    simpa [List.count_cons, add_mul, ite_mul, Finset.sum_add_distrib, ih]
      using add_comm (p x) (weightSum p l)

private lemma count_iff (l : List X) :
    (∀ x, l.count x ≤ 2) ↔
      ∀ p : X → ℤ, (∀ x, 0 ≤ p x) → weightSum p l ≤ 2 * ∑ x, p x := by
  classical
  constructor
  · intro h p hp
    rw [weightSum_all, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast h x) (hp x)
  · intro h x
    have := h (fun y => if y = x then 1 else 0) (fun _ => by split <;> decide)
    have : (l.count x : ℤ) ≤ 2 := by simpa [weightSum_all, mul_ite] using this
    omega

end

lemma valid_iff (s : Pairing I) [Fintype s.name] :
    s.Noncrossing ↔ BoundaryConstraint s.west s.east ∧ PreservesAlternation SymmetricGroupThree
      s.west s.east := by
  constructor
  · classical
    intro h
    refine ⟨⟨(check_iff ..).mp h.tally, fun p hp => ?_⟩, (check_iff ..).mp h.planar⟩
    rw [← weightSum_append]
    exact (count_iff _).mp (fun a => by rw [List.count_append]; exact h.twice a) p hp
  · rintro ⟨h, k⟩
    refine ⟨inferInstance, ?_, (check_iff ..).mpr h.tally, (check_iff ..).mpr k⟩
    intro _ _ a
    rw [← List.count_append]
    exact (count_iff _).mpr (fun p hp => by rw [weightSum_append]; exact h.twice p hp) a

section
variable {x : Web a b}

private def universalColoring {s : x.Coloring X} (h : UniversalColoring s) (Y : Type) :
    (X → Y) ≃ x.Coloring Y :=
  .ofBijective _ (h Y)

abbrev componentData (s : x.Coloring X) (n : I → DotSite x) : Pairing I :=
  ⟨X, leftBoundary s, rightBoundary s, fun i => (n i).read s⟩

lemma componentData_similar {s : x.Coloring X} (h : UniversalColoring s) (n : I → DotSite x) :
    (componentData s n).coloring.Similar (colorData x n) :=
  ⟨⟨universalColoring h Bool, leftBoundary_colorMap s, rightBoundary_colorMap s,
        fun i f => (n i).colorMap f s⟩⟩

lemma componentData_valid [Finite X] {s : x.Coloring X} (h : UniversalColoring s)
    (n : I → DotSite x) :
    (componentData s n).Noncrossing :=
  letI := Fintype.ofFinite X
  (valid_iff _).mpr ⟨h.boundaryConstraint, preservesAlternation_planar x.planar s⟩

lemma dotSite {s : x.Coloring X} (h : UniversalColoring s) (i : X) :
    ∃ n : DotSite x, n.read s = i := by
  refine ⟨⟨fun t => (universalColoring h _).symm t i, ?_⟩, ?_⟩
  · intro U V f t
    obtain ⟨g, rfl⟩ := (universalColoring h _).surjective t
    change (universalColoring h V).symm (universalColoring h V (f ∘ g)) i = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  · change (universalColoring h X).symm (universalColoring h X id) i = i
    rw [Equiv.symm_apply_apply]
    rfl

end

lemma tl (x : Web a b) (n : I → DotSite x) : (colorData x n).TemperleyLieb := by
  obtain ⟨_, _, s, h⟩ := exists_universalColoring x.diagram
  exact ⟨componentData s n, componentData_valid h n, (componentData_similar h n).symm⟩

lemma exists_colorData {p : ExoticSphere.Disk.Matching.Coloring I}
    (tl : p.TemperleyLieb) (w : p.Width a.size b.size) (ok : a.charge = b.charge) :
    ∃ (x : Web a b) (n : I → DotSite x), p.Similar (colorData x n) := by
  obtain ⟨s, h, j⟩ := tl
  have := h.finite
  let := Fintype.ofFinite s.name
  obtain ⟨k, test⟩ := (valid_iff s).mp h
  let f : s.coloring.color := fun _ => false
  obtain ⟨x, t, u, l, r, _⟩ := k.web test
    ((s.width.1 f).symm.trans ((w.to j).1 f))
    ((s.width.2 f).symm.trans ((w.to j).2 f))
    ok 1
  choose n hn using fun i => dotSite u (s.mark i)
  refine ⟨x, n, j.trans ?_⟩
  have : componentData t n = s := by rw [componentData, l, r, funext hn]
  exact this ▸ componentData_similar u n

/-! ## Uniqueness -/

private lemma coloredDiagram {A : Type} {a b : A} (h : ∀ f : A → Bool, f a = f b) : a = b := by
  classical
  symm
  simpa using (h (fun x => decide (x = a))).symm

private lemma readout {A B : Type} [Finite A] [Finite B]
    (t : (A → Bool) ≃ (B → Bool)) :
    ∃ e : A ≃ B, ∀ a b, (∀ f, t f b = f a) → e a = b := by
  have h := Nat.card_congr t
  rw [Nat.card_fun, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  obtain ⟨d⟩ := Finite.card_eq.mp (Nat.pow_right_injective (le_refl 2) h)
  let R := {x : A × B // ∀ f, t f x.2 = f x.1}
  have ha : Function.Injective (fun x : R => d x.val.1) := by
    intro x y he
    replace he := d.injective he
    refine Subtype.ext (Prod.ext he (coloredDiagram ?_))
    intro g
    obtain ⟨f, rfl⟩ := t.surjective g
    rw [x.property, y.property, he]
  have hb : Function.Injective (fun x : R => x.val.2) := by
    intro x y he
    refine Subtype.ext (Prod.ext (coloredDiagram ?_) he)
    intro f
    rw [← x.property f, ← y.property f]
    exact congrArg _ he
  obtain ⟨σ, q⟩ := Equiv.Perm.exists_extending_pair _ _ ha hb
  exact ⟨d.trans σ, fun a b h => q ⟨(a, b), h⟩⟩

private lemma rowsMatch {A B : Type} {t : (A → Bool) ≃ (B → Bool)}
    {e : A ≃ B} (h : ∀ a b, (∀ f, t f b = f a) → e a = b)
    {l : List A} {m : List B} (he : ∀ f, m.map (t f) = l.map f) :
    l.map e = m := by
  induction l generalizing m with
  | nil =>
    have : m = [] := by simpa using he (fun _ => true)
    rw [this]; rfl
  | cons a l ih =>
    cases m with
    | nil => cases he (fun _ => true)
    | cons b m =>
      simp only [List.map_cons, List.cons.injEq] at *
      exact ⟨h a b (fun f => (he f).1), ih (fun f => (he f).2)⟩

private lemma equivOfSimilar {I : Type} {s t : Pairing I} [Finite s.name] [Finite t.name]
    (m : s.coloring.Similar t.coloring) :
    ∃ e : s.name ≃ t.name, s.west.map e = t.west ∧ s.east.map e = t.east ∧
      ∀ i, e (s.mark i) = t.mark i := by
  obtain ⟨j⟩ := m
  obtain ⟨e, h⟩ := readout j.e
  exact ⟨e, rowsMatch h j.west, rowsMatch h j.east, fun i => h _ _ (j.mark i)⟩

lemma webIso {x y : Web a b} {n : I → DotSite x} {m : I → DotSite y}
    (p : (colorData x n).Similar (colorData y m)) :
    ∃ e : WebIso x y, ∀ (i : I) (U : Type) (z : x.Coloring U),
      (m i).read (e.colorEquiv z) = (n i).read z := by
  obtain ⟨X, _, s, h⟩ := exists_universalColoring x.diagram
  obtain ⟨Y, _, t, k⟩ := exists_universalColoring y.diagram
  obtain ⟨e, l, r, mark⟩ := equivOfSimilar
    (((componentData_similar k m).trans p.symm).trans (componentData_similar h n).symm)
  change Y ≃ X at e
  change (leftBoundary t).map e = leftBoundary s at l
  change (rightBoundary t).map e = rightBoundary s at r
  change ∀ i, e ((m i).read t) = (n i).read s at mark
  let g (U : Type) := (universalColoring h U).symm.trans
    ((Equiv.arrowCongr e.symm (.refl _)).trans (universalColoring k U))
  have eq (U : Type) (f : X → U) :
      g U (Coloring.recolor f s) = Coloring.recolor (f ∘ e) t := by
    change g U ((universalColoring h U) f) = _
    unfold g
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨⟨g _, ?_, ?_, ?_⟩, ?_⟩
  · intro U z
    obtain ⟨f, rfl⟩ := (h U).2 z
    rw [eq, leftBoundary_colorMap, leftBoundary_colorMap, ← l, List.map_map]
  · intro U z
    obtain ⟨f, rfl⟩ := (h U).2 z
    rw [eq, rightBoundary_colorMap, rightBoundary_colorMap, ← r, List.map_map]
  · intro U V z d
    obtain ⟨f, rfl⟩ := (h U).2 z
    rw [eq]
    exact eq V (d ∘ f)
  · intro i U z
    change (m i).read (g U z) = _
    obtain ⟨f, rfl⟩ := (h U).2 z
    rw [eq, DotSite.colorMap, DotSite.colorMap, Function.comp_apply, mark]

def markings {B : BinaryOp (webModel a b) (webModel c d) (webModel e f)} (P : Restrictions B)
    {x : Web a b} {y : Web c d}
    (n : I → DotSite x) (m : J → DotSite y) :
    I ⊕ J → DotSite (B.obj x y)
  | .inl i => P.left.dotSite (n i)
  | .inr j => P.right.dotSite (m j)

lemma stack_similar {x : Web a b} {y : Web b c}
    (n : I → DotSite x) (m : J → DotSite y) :
    (colorData (x.stack y) (markings (restrictionsX a b c) n m)).Similar
      ((colorData x n).stack (colorData y m)) := by
  let e : (x.stack y).BinaryColoring ≃ Coloring.CompatibleColors (colorData x n) (colorData y m) :=
    ⟨fun s => ⟨WebSector.leftColors s, WebSector.rightColors s, seam s⟩,
      fun u => glueColors u.l u.r u.eq, glueColors_eta,
      fun _ => Coloring.CompatibleColors.ext (leftColors_glueColors ..) (rightColors_glueColors ..)⟩
  exact ⟨⟨e, fun _ => (leftBoundary_stack _).symm, fun _ => (rightBoundary_stack _).symm,
    fun | .inl _, _ => rfl | .inr _, _ => rfl⟩⟩

lemma side_similar {x : Web a b} {y : Web c d}
    (l : e = a+c) (r : f = b+d)
    (n : I → DotSite x) (m : J → DotSite y) :
    (colorData (x.side y l r) (markings (restrictionsY l r) n m)).Similar
      ((colorData x n).horizontal (colorData y m)) :=
  ⟨⟨sideOut, fun _ => (leftBoundary_side _).symm, fun _ => (rightBoundary_side _).symm,
    fun | .inl _, _ => rfl | .inr _, _ => rfl⟩⟩

abbrev unmarkedData (x : Web a b) := colorData x (fun i : Empty => i.elim)

end

end OAI.Geometry.Skein.SignedDisk.WebSector.Realization
