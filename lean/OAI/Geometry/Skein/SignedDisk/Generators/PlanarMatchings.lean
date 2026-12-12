import OAI.Geometry.Skein.SignedDisk.Generators.Projection

/-!
Removing an outermost arc inductively realizes each noncrossing matching by a planar tangle.
-/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open WebSector.BoundaryOrder
variable {m n : ℕ}

lemma ear_between (e : Combinatorics.NoncrossingMatching.Pairing n) (i : Fin n)
    (hi : i < e.partner i) :
    ∃ j, i ≤ j ∧ e.partner j ≤ e.partner i ∧ (e.partner j).val = j.val + 1 := by
  induction i using (measure (fun i => (e.partner i).val)).wf.induction with | h i ih
  by_cases h : (e.partner i).val = i.val + 1
  · exact ⟨i, le_rfl, le_rfl, h⟩
  let j : Fin n := ⟨i.val + 1, by omega⟩
  have ij : i < j := Nat.lt_succ_self _
  have jj : j < e.partner i := by change i.val + 1 < (e.partner i).val; omega
  obtain ⟨p, q⟩ := e.nested _ _ ij jj
  have jp : j < e.partner j :=
    lt_of_le_of_ne (Nat.succ_le_of_lt p) (e.partner_ne j).symm
  obtain ⟨k, l, r, h⟩ := ih j q jp
  exact ⟨k, ij.le.trans l, r.trans q.le, h⟩

lemma ear_or_reverse (e : Combinatorics.NoncrossingMatching.Pairing (m+n)) :
    (m = n ∧ ∀ i, e.partner i = i.rev) ∨
    (∃ i, (e.partner i).val = i.val + 1 ∧ ((e.partner i).val < m ∨ m ≤ i.val)) := by
  by_cases h : ∀ i, i < e.partner i → i.val < m ∧ m ≤ (e.partner i).val
  swap
  · right
    push Not at h
    obtain ⟨i, hi, k⟩ := h
    obtain ⟨j, l, r, w⟩ := ear_between e i hi
    exact ⟨j, w, by omega⟩
  have crosses (i) : i.val < m ↔ m ≤ (e.partner i).val := by
    rcases lt_or_gt_of_ne (e.partner_ne i) with u|u
    · obtain ⟨l, r⟩ := h (e.partner i) ((e.partner_involutive i).symm ▸ u)
      rw [e.partner_involutive] at r
      exact iff_of_false (not_lt.mpr r) (not_le.mpr l)
    exact iff_of_true (h _ u).1 (h _ u).2
  have anti : StrictAnti e.partner := by
    intro i j u
    by_contra! k
    have x := crosses i
    have y := crosses j
    have v := lt_of_le_of_ne k (e.partner_involutive.injective.ne u.ne)
    by_cases b : i.val < m
    · exact (e.nested i j u (by omega)).2.not_ge k
    have t := e.nested _ _ v (by rw [e.partner_involutive]; omega)
    rw [e.partner_involutive, e.partner_involutive] at t
    exact u.not_gt t.2
  have mono : StrictMono (Fin.rev ∘ e.partner) := by
    intro i j u
    have := anti u
    simp only [Function.comp_apply, Fin.lt_def, Fin.val_rev]
    omega

  have rev (i) : e.partner i = i.rev := by
    have : (e.partner i).rev = i := le_antisymm (mono.le_id i) (mono.id_le i)
    exact (Fin.rev_rev _).symm.trans (congrArg Fin.rev this)
  refine .inl ⟨?_, rev⟩
  by_contra k
  have := crosses ⟨min m n, by omega⟩
  rw [rev, Fin.val_rev] at this
  dsimp only at this
  omega

variable {H : Type} {L : Diagram.Resolution m n}

/-- Boundary word of colours in rim order. -/
def boundaryColor (s : L.Coloring H) : Fin (m+n) → H :=
  Fin.append (Boundary.sourceColors s ∘ (endpointEquiv m).symm) (Boundary.targetColors s ∘
      (endpointEquiv n).symm ∘ Fin.rev)

lemma boundaryColor_left {w : Web a b} (s : w.Coloring H) (i : BoundaryEnds a b) :
    boundaryColor s (order a b (.inl i)) = s.L i := by
  cases i with
  | inl j =>
    change Fin.append _ _ (Fin.castAdd b.size ((endpointEquiv a.size) (.inl j))) = _
    rw [Fin.append_left, comp_apply, Equiv.symm_apply_apply]
    rfl
  | inr j =>
    change Fin.append _ _ (Fin.natAdd a.size ((endpointEquiv b.size) (.inr j)).rev) = _
    rw [Fin.append_right, comp_apply, comp_apply, Fin.rev_rev, Equiv.symm_apply_apply]
    rfl

lemma boundaryColor_right {w : Web a b} (s : w.Coloring H) (i : BoundaryEnds b a) :
    boundaryColor s (order a b (.inr i)) = s.R i := by
  cases i with
  | inl j =>
    change Fin.append _ _ (Fin.natAdd a.size ((endpointEquiv b.size) (.inl j)).rev) = _
    rw [Fin.append_right, comp_apply, comp_apply, Fin.rev_rev, Equiv.symm_apply_apply]
    rfl
  | inr j =>
    change Fin.append _ _ (Fin.castAdd b.size ((endpointEquiv a.size) (.inr j))) = _
    rw [Fin.append_left, comp_apply, Equiv.symm_apply_apply]
    rfl

lemma boundaryColor_partner {w : Web a b} (s : w.Coloring H) (i : Fin (a.size+b.size)) :
    boundaryColor s i = boundaryColor s (w.underlyingMatching.chords.partner i) := by
  change _ = boundaryColor s (pairing w.underlyingMatching.arc i)
  obtain ⟨_, _, ⟨u⟩⟩ := w.hasUnderlyingMatching
  obtain ⟨j|j,rfl⟩ := (order a b).surjective i
  · rw [at_left, boundaryColor_left, boundaryColor_right, u.across]
  · rw [at_right, boundaryColor_right, boundaryColor_left, u.across, Equiv.apply_symm_apply]

lemma targetColor_West (s : L.Coloring H) (i : Fin (m+n)) (h : i.val < m) :
    (leftBoundary s)[i.val]? = some (boundaryColor s i) := by
  have p := getElem?_ofFn (Boundary.sourceColors s ∘ (endpointEquiv m).symm) ⟨i.val, h⟩
  refine p.trans (congrArg some ?_)
  exact (Fin.append_left ..).symm

lemma targetColor_East (s : L.Coloring H) (i : Fin (m+n)) (h : m ≤ i.val) :
    (rightBoundary s)[i.rev.val]? = some (boundaryColor s i) := by
  let j : Fin n := ⟨i.val - m, by omega⟩
  have e : i.rev.val = j.rev.val := by simp only [j,Fin.val_rev]; omega
  have f : i = Fin.natAdd m j := Fin.ext (by simp only [j, Fin.val_natAdd];omega)
  rw [e, f]
  unfold boundaryColor
  rw [Fin.append_right]
  exact getElem?_ofFn _ _

lemma web_outermost (w : Web a b) :
    (∀ s : w.BinaryColoring, leftBoundary s = rightBoundary s) ∨
    (∃ k, ∀ s : w.BinaryColoring, Dyad k (leftBoundary s)) ∨
    (∃ k, ∀ s : w.BinaryColoring, Dyad k (rightBoundary s)) := by
  rcases ear_or_reverse w.underlyingMatching.chords with ⟨l,r⟩|⟨i,e,h|h⟩
  · left
    intro s
    apply List.ext_getElem?
    intro k
    by_cases h : k < a.size
    · let i : Fin (a.size+b.size) := ⟨k, by omega⟩
      have t := targetColor_East s i.rev (by simp only [i, Fin.val_rev]; omega)
      rw [Fin.rev_rev, ← r] at t
      change (leftBoundary s)[i.val]? = (rightBoundary s)[i.val]?
      rw [targetColor_West s i h, t, boundaryColor_partner s i]
    · rw [List.getElem?_eq_none (by rw [leftBoundary_length]; omega),
        List.getElem?_eq_none (by rw [rightBoundary_length]; omega)]
  · refine .inr (.inl ⟨i.val, fun s => ⟨by rw [leftBoundary_length]; omega, ?_⟩⟩)
    rw [← e, targetColor_West s i (by omega), targetColor_West s _ h, boundaryColor_partner s i]
  · let j := w.underlyingMatching.chords.partner i
    have r : i.rev.val = j.rev.val + 1 := by simp only [j,Fin.val_rev]; omega
    refine .inr (.inr ⟨j.rev.val, fun s => ⟨?_, ?_⟩⟩)
    · rw [rightBoundary_length]
      have : i.rev.val < b.size := by rw [Fin.val_rev]; omega
      omega
    · rw [← r, targetColor_East s i h, targetColor_East s j (by dsimp [j];omega), boundaryColor_partner s i]

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

lemma runs_root (w : Web a b) : WebSector.ExtendsColors w w.underlyingMatching.web :=
  extendsColors_iff.mpr w.underlyingMatching.root_web.symm

lemma AdmitsOrientation.root {w : BoundaryWeb A B} (h : AdmitsOrientation A B w) :
    AdmitsOrientation A B w.underlyingMatching.web := by
  obtain ⟨s, l, r⟩ := h
  obtain ⟨t, i⟩ := runs_root w s
  obtain ⟨j, k⟩ := (WebSector.aligned_iff ..).mp i
  exact ⟨t, j ▸ l, k ▸ r⟩

variable {k : ℕ}

lemma cap_stack_thin {x : Web a b} {y : Web b c}
    (h : HasSmoothingType k .cap x.diagram) (p : CircleFree y) : CircleFree (x.stack y) := by
  intro s t i
  obtain ⟨l, r⟩ := (WebSector.aligned_iff ..).mp i
  rw [leftBoundary_stack, leftBoundary_stack] at l
  rw [rightBoundary_stack, rightBoundary_stack] at r
  have e : rightBoundary (leftColors s) = rightBoundary (leftColors t) := by
    rw [← (h.fits (leftColors s)).2, ← (h.fits (leftColors t)).2, l]
  exact stack_ext (h.thin ((WebSector.aligned_iff ..).mpr ⟨l, e⟩))
    (p ((WebSector.aligned_iff ..).mpr ⟨by rw [← seam, ← seam, e], r⟩))

lemma stack_cup_thin {x : Web a b} {y : Web b c}
    (p : CircleFree x) (h : HasSmoothingType k .cup y.diagram) : CircleFree (x.stack y) := by
  intro s t i
  obtain ⟨l, r⟩ := (WebSector.aligned_iff ..).mp i
  rw [leftBoundary_stack, leftBoundary_stack] at l
  rw [rightBoundary_stack, rightBoundary_stack] at r

  have e : leftBoundary (rightColors s) = leftBoundary (rightColors t) := by
    rw [← (h.fits (rightColors s)).2, ← (h.fits (rightColors t)).2, r]
  exact stack_ext (p ((WebSector.aligned_iff ..).mpr ⟨l, by rw [seam, seam, e]⟩))
    (h.thin ((WebSector.aligned_iff ..).mpr ⟨e, r⟩))

lemma strip_length {w : List Bool} {n : ℕ}
    (h : Dyad k w) (l : w.length = n + 2) :
    (removePair k w).length = n := by
  have := h.1
  simp only [removePair, List.length_append, List.length_take, List.length_drop]
  omega

lemma trim_left {w : Web a b} (h : CircleFree w)
    (ear : ∀ s : w.BinaryColoring, Dyad k (leftBoundary s)) (len : a.size = c.size + 2)
    {cup : Web c a} {cap : Web a c}
    (u : HasSmoothingType k .cup cup.diagram) (d : HasSmoothingType k .cap cap.diagram) :
    Nonempty (WebIso w (cap.stack (cup.stack w).underlyingMatching.web)) := by
  refine ⟨circleFreeWebIso h (cap_stack_thin d (cup.stack w).underlyingMatching.circleFree)
      (fun s => ?_)⟩
  have l := strip_length (ear s) ((leftBoundary_length s).trans len)
  obtain ⟨f, l₁, r₁⟩ := of_style u l (leftBoundary_length s) ⟨ear s, rfl⟩
  obtain ⟨g, l₂, r₂⟩ := of_style d (leftBoundary_length s) l ⟨ear s, rfl⟩
  obtain ⟨t, i⟩ := runs_root (cup.stack w) (glueColors f s r₁)
  rw [WebSector.aligned_iff, leftBoundary_stack, rightBoundary_stack, leftColors_glueColors,
      rightColors_glueColors, l₁] at i

  refine ⟨glueColors g t (r₂.trans i.1), ?_⟩
  rw [WebSector.aligned_iff, leftBoundary_stack, rightBoundary_stack, leftColors_glueColors,
      rightColors_glueColors]
  exact ⟨l₂.symm, i.2⟩

lemma trim_right {w : Web a b} (h : CircleFree w)
    (ear : ∀ s : w.BinaryColoring, Dyad k (rightBoundary s)) (len : b.size = c.size + 2)
    {cup : Web c b} {cap : Web b c}
    (u : HasSmoothingType k .cup cup.diagram) (d : HasSmoothingType k .cap cap.diagram) :
    Nonempty (WebIso w ((w.stack cap).underlyingMatching.web.stack cup)) := by
  refine ⟨circleFreeWebIso h (stack_cup_thin (w.stack cap).underlyingMatching.circleFree u)
      (fun s => ?_)⟩
  have l := strip_length (ear s) ((rightBoundary_length s).trans len)
  obtain ⟨f, l₁, r₁⟩ := of_style d (rightBoundary_length s) l ⟨ear s, rfl⟩
  obtain ⟨g, l₂, r₂⟩ := of_style u l (rightBoundary_length s) ⟨ear s, rfl⟩
  obtain ⟨t, i⟩ := runs_root (w.stack cap) (glueColors s f l₁.symm)
  rw [WebSector.aligned_iff, leftBoundary_stack, rightBoundary_stack, leftColors_glueColors,
      rightColors_glueColors, r₁] at i
  refine ⟨glueColors t g (i.2.symm.trans l₂.symm), ?_⟩
  rw [WebSector.aligned_iff, leftBoundary_stack, rightBoundary_stack, leftColors_glueColors,
      rightColors_glueColors]
  exact ⟨i.1, r₂.symm⟩

def PlanarRealizable {A B : OrientedBoundary} (w : BoundaryWeb A B) :=
  ∀ (s : OrderedEnds A) (t : OrderedEnds B), PlanarFeet s.boundary → PlanarFeet t.boundary →
    ∃ X : Generators.BasedTangle s t, PlanarFramed X.toTangle ∧ RepresentsColorings X.toTangle w

lemma PlanarRealizable.stack {x : BoundaryWeb A B} {y : BoundaryWeb B C}
    (h : PlanarRealizable x) (j : PlanarRealizable y) : PlanarRealizable (x.stack y) := by
  intro s t l r
  obtain ⟨u, v⟩ := planarFeet_orderedEnds B
  obtain ⟨X, p, q⟩ := h s u l v
  obtain ⟨Y, a, b⟩ := j u t v r
  exact ⟨X.stack Y .mid, p.stack a (X.meets Y) _, q.stack b (X.meets Y)⟩

lemma PlanarRealizable.via {x y : BoundaryWeb A B} (h : PlanarRealizable y) (e : WebIso x y) :
    PlanarRealizable x := by
  intro s t l r
  obtain ⟨X, p, q⟩ := h s t l r
  exact ⟨X, p, q.via e.symm⟩

section

open Lee.BasedTangle Lee.Diagram

lemma blue_injective : Injective orientedBoundaryColors := by
  rintro ⟨m, x⟩ ⟨n, y⟩ e
  have l : m = n := by simpa only [orientedColoring_length] using congrArg List.length e
  subst n
  exact congrArg _ ((orient m).injective (List.ofFn_injective e))

lemma arc_of_dyad {n : ℕ} (i : Position n) (y : Orientations (n+2))
    (h : Dyad i.val (orientedBoundaryColors ⟨_, y⟩)) : CupDirections i (y ∘ i.skipPair) y := by
  have e := (dyad_ofFn i (orient _ y)).mp h
  change checkerboardColor (checkerboard i.top) _ = checkerboardColor (checkerboard i.bot) _ at e
  exact ⟨(checkerboardColor_eq_iff _ _ _).mp (edge_opp i ▸ e), rfl⟩

lemma turns_of_dyad (h : Dyad k (orientedBoundaryColors A)) :
    ∃ B : OrientedBoundary, A.n = B.n + 2 ∧
    (∃ cup : BoundaryWeb B A, HasSmoothingType k .cup cup.diagram ∧ AdmitsOrientation B A cup ∧
        PlanarRealizable cup) ∧
    (∃ cap : BoundaryWeb A B, HasSmoothingType k .cap cap.diagram ∧ AdmitsOrientation A B cap ∧
        PlanarRealizable cap) := by
  have l : k+2 ≤ A.n := (orientedColoring_length A) ▸ h.1
  obtain ⟨m, e⟩ : ∃ m, A.n = m + 2 := ⟨A.n-2, by omega⟩
  rcases A with ⟨n, y⟩
  change n = _ at e
  subst n
  let i : Position m := ⟨k, Nat.lt_succ_of_le (Nat.le_of_add_le_add_right l)⟩
  have a := arc_of_dyad i y h
  refine ⟨⟨_, y ∘ i.skipPair⟩, rfl, ?_, ?_⟩
  · let step : Step _ _ := .cup i _ _ a
    let p := turnLayouts.cup i _ _ a
    exact ⟨p.web, p.hasSmoothingType, true_step step p.hasSmoothingType,
      fun _ _ ls lt => draw_turn ls lt step trivial p.hasSmoothingType⟩
  · let step : Step _ _ := .cap i _ _ a
    let p := turnLayouts.cap i _ _ a
    exact ⟨p.web, p.hasSmoothingType, true_step step p.hasSmoothingType,
      fun _ _ ls lt => draw_turn ls lt step trivial p.hasSmoothingType⟩

end

lemma drawn {w : BoundaryWeb A B} (p : CircleFree w) (h : AdmitsOrientation A B w) :
    PlanarRealizable w := by
  obtain ⟨n, e⟩ : ∃ n, A.n + B.n = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing A B with | h n ih
  obtain ⟨s, l, r⟩ := h
  have t : AdmitsOrientation A B w := ⟨s, l, r⟩
  rcases web_outermost w with a|⟨k,a⟩|⟨k,a⟩
  · have : A = B := blue_injective (l.symm.trans ((a s).trans r))
    subst B
    exact PlanarRealizable.via (fun _ _ => draw_through) (intoThrough p fun u => (a u).symm)
  · obtain ⟨C, len, ⟨cup, u, b, _⟩, ⟨cap, d, _, z⟩⟩ := turns_of_dyad (l ▸ a s)
    have m : C.n+B.n < n := by omega
    have j := ih _ m (cup.stack w).underlyingMatching.circleFree (b.stack t).root rfl
    exact (z.stack j).via (trim_left p a (by rw [boundary_size, boundary_size, len]) u d).some
  · obtain ⟨C, len, ⟨cup, u, _, z⟩, ⟨cap, d, b, _⟩⟩ := turns_of_dyad (r ▸ a s)
    have m : A.n+C.n < n := by omega
    have j := ih _ m (w.stack cap).underlyingMatching.circleFree (t.stack b).root rfl
    exact (j.stack z).via (trim_right p a (by rw [boundary_size, boundary_size, len]) u d).some

theorem draw (p q : Boundary) (hp : PlanarFeet p) (hq : PlanarFeet q)
    (w : BoundaryWeb p.boundary q.boundary) (h : CircleFree w)
      (t : AdmitsOrientation p.boundary q.boundary w) :
    ∃ X : MovieMap.BasedTangle p q, PlanarFramed X.toTangle ∧ RepresentsColorings X.toTangle w :=
  drawn h t (p.orderedEnds rfl) (q.orderedEnds rfl) hp hq

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

open Lee.BasedTangle

/-- Feet alternate starting with sign s. -/
def ConstantBoundaryColor (s : Bool) (A : OrientedBoundary) : Prop :=
  orientedBoundaryColors A = List.replicate A.n s

variable {s : Bool}

lemma constantBoundaryColor_iff :
    ConstantBoundaryColor s A ↔ ∀ i, A.directions i = changeShade i.val s := by
  constructor
  · intro h i
    have k := orientedColoring_getElem? A i.val
    rw [h] at k
    simp [ResolutionCube.direction] at k
    rw [k, changeShade_invol]
  · intro h
    apply List.ext_getElem?
    intro k
    rw [orientedColoring_getElem?]
    by_cases b : k < A.n
    · simp [ResolutionCube.direction, b, h, changeShade_invol]
    · simp [ResolutionCube.direction, b]

lemma constantBoundaryColor_empty (h : A.n = 0) : ConstantBoundaryColor s A :=
  constantBoundaryColor_iff.mpr fun i => False.elim (by have := i.isLt; omega)

lemma ConstantBoundaryColor.admitsOrientation (h : ConstantBoundaryColor s A)
    (k : ConstantBoundaryColor s B) (w : BoundaryWeb A B) :
    AdmitsOrientation A B w := by
  obtain ⟨X, _, p, _⟩ := exists_universalColoring w.diagram
  exact ⟨p.recolor (fun _ => s), by rw [leftBoundary_colorMap,h,List.map_const',leftBoundary_length,boundary_size A],
    by rw [rightBoundary_colorMap,k,List.map_const',rightBoundary_length,boundary_size B]⟩

private lemma positiveHorizontal_even (n : ℕ) (b : n%2 = 0) (h : ℤ) :
    totalDirection h (List.replicate n s) = 0 := by
  match n with
  | 0 => rfl
  | 1 => omega
  | n+2 =>
    rw [List.replicate_succ, List.replicate_succ, totalDirection_cons, totalDirection_cons,
      positiveHorizontal_even n (by omega), add_zero, add_comm h, changeShade_add, comp_apply, changeShade_one]
    cases changeShade h s <;> rfl

lemma constantBoundaryColor_any (a : BoundaryDegree) (h : a.charge = 0) (s) :
    ∃ A : OrientedBoundary, ConstantBoundaryColor s A ∧ ResolutionCube.rowModel.degree A = a := by
  let A : OrientedBoundary := ⟨a.size, fun i => changeShade i.val s⟩
  have m : ConstantBoundaryColor s A := constantBoundaryColor_iff.mpr fun _ => rfl
  refine ⟨A, m, BoundaryDegree.ext (boundary_size A) ?_⟩
  have e : A.n % 2 = 0 := by change a.size % 2 = 0; have := a.parity; omega
  change (degreeOfBoundary A).charge = _
  rw [← totalDirection_degreeOfBoundary, ← orientedBoundaryColors, m, positiveHorizontal_even _ e, h]

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

def OrderedStrands (X : Tangle A B) : Prop :=
  ∀ (t : ℝ) (v : TransversePlane), (t, v) ∈ MovieMap.support X.field →
    MovieMap.Blackboard (restrict X.field t v) ∧
    ∀ w : TransversePlane, (t, w) ∈ MovieMap.support X.field → v.1 = w.1 → v = w

namespace OrderedStrands

variable {X : Tangle A B} {Y : Tangle B C}

lemma blackboard (h : OrderedStrands X) : Generators.Blackboard X :=
  fun _ m => (h _ _ m).1

lemma injectiveProjection (h : OrderedStrands X) : InjectiveProjection X := by
  constructor
  · rintro ⟨t, v⟩ m ⟨u, w⟩ n e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact Prod.ext rfl ((h _ _ m).2 w n e)
  · intro p m e
    have := (h.blackboard p m).1
    simp [e] at this

lemma planarFramed (h : PlanarFramed X) : OrderedStrands X :=
  fun _ _ m => ⟨h.2 _ m, fun _ n e => Prod.ext e ((h.1 _ m).trans (h.1 _ n).symm)⟩

lemma adapter {x : MovieMap.BasedTangle p q} (h : BoundaryConnector x) :
    OrderedStrands x.toTangle := by
  intro t v m
  obtain ⟨k, j⟩ := h.via t
  refine ⟨h.blackboard t v (j v m), fun w n e => ?_⟩
  let f : Ends p.boundary := ⟨_, k⟩
  obtain ⟨i, rfl⟩ : v ∈ range f.pts := f.marked ▸ j v m
  obtain ⟨k, rfl⟩ : w ∈ range f.pts := f.marked ▸ j w n
  exact congrArg _ (f.increasing.injective e)

lemma fit (h : OrderedStrands X) (a : Subinterval) : OrderedStrands (X.fit a) := by
  intro t v m
  obtain ⟨b, i⟩ := h (a.read t) v (a.support_send.mp m)
  refine ⟨?_, fun _ n => i _ (a.support_send.mp n)⟩
  change MovieMap.Blackboard (restrict (a.send _) t v)
  rwa [Scale.restrict_send]

private lemma copy {A' B' : OrientedBoundary} {Y : Tangle A' B'}
    (h : OrderedStrands X) (t : ℝ) (e : ∀ v, Y.field (t, v) = X.field (t, v))
    (v : TransversePlane) (m : (t, v) ∈ MovieMap.support Y.field) :
    MovieMap.Blackboard (restrict Y.field t v) ∧
    ∀ w : TransversePlane, (t, w) ∈ MovieMap.support Y.field → v.1 = w.1 → v = w := by
  have j w (n : (t, w) ∈ MovieMap.support Y.field) : (t, w) ∈ MovieMap.support X.field :=
    fun z => n ((e w).trans z)
  unfold MovieMap.restrict
  rw [e v]
  obtain ⟨b, i⟩ := h t v (j v m)
  exact ⟨b, fun w n => i w (j w n)⟩

lemma stack (h : OrderedStrands X) (k : OrderedStrands Y) (e : X.rightEnd = Y.leftEnd)
    (a : AdjacentIntervals) :
    OrderedStrands (X.stack Y e a) := by
  intro t
  rcases (tangle_mate X Y e).either a t with l|r
  · exact (h.fit a.left).copy t l
  · exact (k.fit a.right).copy t r

lemma draw (p q : Boundary) (w : BoundaryWeb p.boundary q.boundary)
    (h : CircleFree w) (t : AdmitsOrientation p.boundary q.boundary w) :
    ∃ X : MovieMap.BasedTangle p q, OrderedStrands X.toTangle ∧
      RepresentsColorings X.toTangle w := by
  obtain ⟨s, hs⟩ := planarFeet_orderedEnds p.boundary
  obtain ⟨r, hr⟩ := planarFeet_orderedEnds q.boundary
  obtain ⟨X, f, k⟩ := Generators.draw s.boundary r.boundary hs hr w h t
  let i : MovieMap.BasedTangle p s.boundary := connector rfl
  let j : MovieMap.BasedTangle r.boundary q := connector rfl
  have l : BoundaryConnector i := connector_good (p := p) (q := s.boundary) rfl
  have n : BoundaryConnector j := connector_good (p := r.boundary) (q := q) rfl
  refine ⟨(i.stack X .mid).stack j .mid,
    ((adapter l).stack (planarFramed f) (i.meets X) .mid).stack (adapter n)
      ((i.stack X .mid).meets j) .mid, ?_⟩
  have b : RepresentsColorings (i.stack X .mid).toTangle w :=
    ((representsColorings_via l.via).stack k (i.meets X)).via (WebSector.stackLeftUnitor w)
  exact (b.stack (representsColorings_via n.via) ((i.stack X .mid).meets j)).via
    (WebSector.stackRightUnitor w)

end OrderedStrands

end

end OAI.Geometry.Skein.SignedDisk.Generators
