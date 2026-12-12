import OAI.Geometry.Skein.SignedDisk.Generators.BraidEquivalence
import OAI.Geometry.Skein.SignedDisk.Generators.HandlePlacement

/-!
Handles realize the dot operators, and a circle gives a degree-four map of the empty object.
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

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.TwistedComplex OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory} {t : Base}

variable {r s g h : Boundary}
set_option backward.isDefEq.lazyProjDelta false

open Lee Lee.Complexes Lee.Complexes.Matching
open TangleMovie TangleMovie.Foam
open scoped Matrix

variable {I : Type} [Fintype I]

namespace CircleBasis
variable {x y : Web a b}

lemma few (D : CircleBasis x y I) (hx : CircleFree x) (hy : CircleFree y) :
    Fintype.card I ≤ Fintype.card (BoundaryEnds a b) := by
  let f (u : I → Bool) : BoundaryEnds a b → Bool := (D.alignedColors u).source.L
  have t := Fintype.card_le_of_injective f (by
    intro u v e
    refine D.alignedColors.injective (CompatiblePair.ext_of_eq (hx.pairingEquiv.unique e)
        (hy.pairingEquiv.unique ?_))
    rw [← (D.alignedColors u).left_eq, ← (D.alignedColors v).left_eq]; exact e)
  rwa [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Nat.pow_le_pow_iff_right
      (by decide)] at t

variable (D : CircleBasis x x I)

include D in
lemma count_self (hx : CircleFree x) :
    Fintype.card I = Fintype.card (BoundaryEnds a b) := by
  apply le_antisymm (D.few hx hx)
  let f (u : BoundaryEnds a b → Bool) : I → Bool :=
    D.alignedColors.symm ⟨hx.pairingEquiv.extend u, hx.pairingEquiv.extend u, rfl, rfl⟩
  have t := Fintype.card_le_of_injective f (by
    intro u v e
    have k : (hx.pairingEquiv.extend u).L = (hx.pairingEquiv.extend v).L :=
      congrArg (fun d => d.source.L) (D.alignedColors.symm.injective e)
    rwa [ThroughMatching.left_extend, ThroughMatching.left_extend] at k)
  rwa [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Nat.pow_le_pow_iff_right
      (by decide)] at t

include D in
lemma minDegree_self (hx : CircleFree x) :
    minDegree a b I = 0 := by
  rw [minDegree, D.count_self hx, sub_self]

lemma blank_self (hx : CircleFree x) :
    ∃ c : ℂ, D.cellMatrix ∅ = c • (1 : x.Matrix x) := by
  let : Nonempty x.BinaryColoring := ⟨hx.pairingEquiv.extend (fun _ => true)⟩
  obtain ⟨c, e⟩ := D.low (f := 1) (by rw [D.minDegree_self hx]; exact x.one_inDegree)
  have h : c ≠ 0 := by rintro rfl; exact one_ne_zero (e.trans (zero_smul ..))
  exact ⟨c⁻¹, by rw [e, inv_smul_smul₀ h]⟩

end CircleBasis

lemma single_dotMatrix {x : Web a b} (hx : CircleFree x)
    (one : Fintype.card (BoundaryEnds a b) = 1)
    {f : x.Matrix x} (hf : IsPolynomialAt 2 f) {l} (lt : l < b.size) :
    ∃ c : ℂ, f = c • dotMatrix (targetColor x l) := by
  obtain ⟨I, _, ⟨D⟩⟩ := exists_circleBasis x x
  obtain ⟨k, t⟩ := D.slot lt
  have ct := (D.count_self hx).trans one
  obtain ⟨d, e⟩ := D.only hf (insert k ∅) (by
    intro s n h
    rw [CircleBasis.qDegree, D.minDegree_self hx] at h
    have cs : s.card = 1 := by omega
    rw [Finset.eq_univ_of_card _ (cs.trans ct.symm)]
    exact (Finset.eq_univ_of_card _ (by simp [ct])).symm)
  obtain ⟨g, j⟩ := D.blank_self hx

  rw [D.insert_eq ∅ (by simp) _ t, j, Matrix.mul_smul, Matrix.mul_one, smul_smul] at e
  exact ⟨_, e⟩

namespace PlanarRepresentative

lemma realizesFootDots_throughTangle (l : PlanarFeet p) (one : p.boundary.n = 1) :
    (throughTangle l).RealizesFootDots := by
  obtain ⟨m, b, e⟩ := handle p one
  obtain ⟨f, n, h⟩ :=
    realizesMatrix_boundaryDetermined (U := throughTangle l) (W := throughTangle l) m b
  rw [e] at h
  intro i lt
  obtain ⟨c, rfl⟩ := single_dotMatrix (through_circleFree _) (by
    have w := boundaryArity_eq_card p.boundary p.boundary
    rw [boundaryArity_self, one] at w
    exact_mod_cast w.symm) h.choose lt
  have k : c ≠ 0 := by rintro rfl; exact n (zero_smul ..)
  simpa [inv_smul_smul₀ k] using h.smul c⁻¹

variable {x y : OrderedBoundaryWeb p q} {U : PlanarRepresentative p q x}

private lemma realizesMatrix_conj {i : ℤ} {F : x.Matrix x}
    (hf : U.RealizesMatrix U i F) (e : WebIso x y) (G : y.Matrix y)
    (h : e.mat * F = G * e.mat) :
    (U.via e).RealizesMatrix (U.via e) i G := by
  obtain ⟨l, r⟩ := realizesMatrix_via U e
  have t := (l.mul hf).mul r
  rwa [h, Matrix.mul_assoc, e.mat_cancel', Matrix.mul_one, zero_add, add_zero] at t

lemma RealizesFootDots.via (h : U.RealizesFootDots) (e : WebIso x y) :
    (U.via e).RealizesFootDots := by
  intro l lt
  apply realizesMatrix_conj (h l lt)
  rw [WebIso.tensorMatrix_iff]
  simp [dotMatrix, Matrix.diagonal_apply, targetColor, e.rightBoundary]

lemma RealizesParameter.via (h : U.RealizesParameter) (e : WebIso x y) :
    (U.via e).RealizesParameter :=
  realizesMatrix_conj h _ _ (by simp)

variable {z : OrderedBoundaryWeb q r} {V : PlanarRepresentative q r z}

lemma RealizesParameter.stack (h : U.RealizesParameter) (V : PlanarRepresentative q r z)
    (H : GeneratorLayouts) :
    (U.stack V H).RealizesParameter := by
  have t := RealizesMatrix.stack H h V.realizesMatrix_one
  rw [stackMatrix_one] at t
  exact t

lemma realizesMatrix_left (H : GeneratorLayouts) (V : PlanarRepresentative q r z)
    {f : x.BinaryColoring → Bool} (h : U.RealizesMatrix U 2 (dotMatrix f)) :
    (U.stack V H).RealizesMatrix (U.stack V H) 2 (dotMatrix (fun t => f (leftColors t))) := by
  have e : stackMatrix (dotMatrix f) (1 : z.Matrix z) = dotMatrix (fun t => f (leftColors t)) := by
    ext t v
    simp only [stackMatrix_entry, dotMatrix, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases l : t = v
    · subst v; simp
    rw [ite_eq_right l]
    split_ifs with a b
    · exact (l (stack_ext a b)).elim
    all_goals simp
  rw [← e]
  exact h.stack H V.realizesMatrix_one

lemma realizesFootDots_stack (U : PlanarRepresentative p q x) (H : GeneratorLayouts)
    (k : V.RealizesFootDots) :
    (U.stack V H).RealizesFootDots := by
  intro l lt
  have e :
      stackMatrix (1 : x.Matrix x) (dotMatrix (targetColor z l)) =
        dotMatrix (targetColor (x.stack z) l) := by
    ext t v
    simp only [stackMatrix_entry, dotMatrix, Matrix.diagonal_apply, Matrix.one_apply, targetColor,
        rightBoundary_stack t]
    by_cases h : t = v
    · subst v; simp
    rw [ite_eq_right h]

    split_ifs with a b
    · exact (h (stack_ext a b)).elim
    all_goals simp
  rw [← e]
  exact U.realizesMatrix_one.stack H (k _ lt)

private lemma pairY_lo {a b c d e f : BoundaryDegree}
    (x : Web a b) (y : Web c d) (l : e = a+c) (r : f = b+d)
    (j : ℤ) {i : ℕ} (lt : i < b.size) :
    ∃ c : ℂˣ, sideMatrix l r j (dotMatrix (targetColor x i)) (1 : y.Matrix y) =
      (c : ℂ) • dotMatrix (targetColor (x.side y l r) i) := by
  use phaseFactor y.phaseProfile y.phaseProfile j a.charge
  ext t v
  rw [sideMatrix_entry, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [dotMatrix, Matrix.diagonal_apply, Matrix.one_apply,
    targetColor, rightBoundary_side t, List.getElem?_append, rightBoundary_length, ite_eq_left lt]
  by_cases h : t = v
  · subst v; simp
  rw [ite_eq_right h]
  split_ifs with a b
  · exact (h (side_ext a b)).elim
  all_goals simp

private lemma pairY_hi {a b c d e f : BoundaryDegree}
    (x : Web a b) (y : Web c d) (l : e = a+c) (r : f = b+d)
    (j : ℤ) {i : ℕ} (lt : ¬i < b.size) :
    ∃ c : ℂˣ, sideMatrix l r j (1 : x.Matrix x) (dotMatrix (targetColor y (i-b.size))) =
      (c : ℂ) • dotMatrix (targetColor (x.side y l r) i) := by
  use phaseFactor y.phaseProfile y.phaseProfile j a.charge
  ext t v
  rw [sideMatrix_entry, Matrix.smul_apply, smul_eq_mul]
  congr 1

  simp only [dotMatrix, Matrix.diagonal_apply, Matrix.one_apply,
    targetColor, rightBoundary_side t, List.getElem?_append, rightBoundary_length, ite_eq_right lt]
  by_cases h : t = v
  · subst v; simp
  rw [ite_eq_right h]
  split_ifs with a b
  · exact (h (side_ext a b)).elim
  all_goals simp

lemma RealizesFootDots.juxtapose {w : OrderedBoundaryWeb r s} {N : PlanarRepresentative r s w}
    (h : U.RealizesFootDots) (k : N.RealizesFootDots) (H : GeneratorLayouts) :
      (U.juxtapose N H).RealizesFootDots := by
  intro i lt
  by_cases l : i < (ResolutionCube.rowModel.degree q.boundary).size
  · obtain ⟨c, e⟩ := pairY_lo x w (degree_join ..) (degree_join ..) 0 l
    have t := ((h _ l).juxtapose H N.realizesMatrix_one).smul (c : ℂ)⁻¹
    rwa [e, inv_smul_smul₀ c.ne_zero, add_zero] at t
  · obtain ⟨c, e⟩ := pairY_hi x w (degree_join ..) (degree_join ..) 2 l
    have u :
        i - (ResolutionCube.rowModel.degree q.boundary).size <
          (ResolutionCube.rowModel.degree s.boundary).size := by
      rw [degree_join] at lt
      change _ < (ResolutionCube.rowModel.degree q.boundary).size +
        (ResolutionCube.rowModel.degree s.boundary).size at lt
      omega
    have t := (U.realizesMatrix_one.juxtapose H (k _ u)).smul (c : ℂ)⁻¹
    rwa [e, inv_smul_smul₀ c.ne_zero, zero_add] at t

def HasDotRepresentative (p : Boundary) : Prop :=
  ∃ U : PlanarRepresentative p p (WebSector.through _), U.RealizesFootDots

lemma HasDotRepresentative.planarFeet (h : HasDotRepresentative p) : PlanarFeet p :=
  h.choose.planarFramed.planarFeet.1

lemma HasDotRepresentative.install (U : PlanarRepresentative p q x) (H : GeneratorLayouts)
    (h : HasDotRepresentative q) :
    ∃ V : PlanarRepresentative p q x, V.RealizesFootDots :=
  let ⟨_, k⟩ := h
  ⟨_, (realizesFootDots_stack U H k).via (WebSector.stackRightUnitor _)⟩

lemma HasDotRepresentative.join (h : HasDotRepresentative p) (k : HasDotRepresentative r)
    (H : GeneratorLayouts) :
    HasDotRepresentative (p.join r .mid) :=
  let ⟨_, l⟩ := h
  let ⟨_, w⟩ := k
  ⟨_, (l.juxtapose w H).via (throughY _)⟩

private lemma hasDotRepresentative_aux (H : GeneratorLayouts) (l : List Bool) :
    ∃ p : Boundary, p.row = l ∧ HasDotRepresentative p := by
  induction l with
  | nil =>
    obtain ⟨s, h⟩ := planarFeet_orderedEnds ⟨0, Fin.elim0⟩
    refine ⟨s.boundary, by rfl, throughTangle h, ?_⟩
    intro i lt
    rw [boundary_size] at lt
    exact (Nat.not_lt_zero i lt).elim
  | cons b l ih =>
    obtain ⟨p, rfl, k⟩ := ih
    obtain ⟨s, h⟩ := planarFeet_orderedEnds ⟨1, fun _ => b⟩
    have prep : HasDotRepresentative s.boundary := ⟨_, realizesFootDots_throughTangle h rfl⟩
    exact ⟨_, (Boundary.row_join ..), prep.join k H⟩

lemma hasDotRepresentative (H : GeneratorLayouts) (A : OrientedBoundary) :
    ∃ p : Boundary, p.boundary = A ∧ HasDotRepresentative p := by
  obtain ⟨p, e, k⟩ := hasDotRepresentative_aux H (List.ofFn A.directions)
  refine ⟨p, ?_, k⟩
  suffices ∀ (A B :
        OrientedBoundary), List.ofFn A.directions = List.ofFn B.directions → A = B from this _ _ e
  rintro ⟨m, x⟩ ⟨n, y⟩ g
  change List.ofFn x = List.ofFn y at g
  have l : m = n := by simpa using congrArg List.length g
  subst n
  rw [List.ofFn_injective g]

end PlanarRepresentative

end

end OAI.Geometry.Skein.SignedDisk.Generators

/-! Obtaining degree 4 on the empty object using a one-loop ring. -/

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

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.TwistedComplex OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory} {t : Base}

variable {r s g h : Boundary}
set_option backward.isDefEq.lazyProjDelta false

open Lee Lee.Complexes Lee.Complexes.Matching
open TangleMovie TangleMovie.Foam
open scoped Matrix

private lemma signed_sum_ne_zero {L : Type} [Fintype L] (e : L ≃ Bool)
    (v : L → ℂ) (n : ∀ l, v l ≠ 0) (h : ∑ l, v l = 0) :
    ∑ l, Lee.sign (e l) * v l ≠ 0 := by
  rw [← e.symm.sum_comp] at h ⊢
  simp [Lee.sign] at *
  intro g
  apply n (e.symm true)
  linear_combination (h + g) / 2

private lemma dotted_composite_ne_zero {x y : Web a b} (e : y.BinaryColoring ≃ Bool)
    (F : x.Matrix y) (G : y.Matrix x)
    (f : ∀ i j, F i j ≠ 0) (g : ∀ i j, G i j ≠ 0)
    (z : G * F = 0) (u : x.BinaryColoring) :
    (G * (dotMatrix e * F)) u u ≠ 0 := by
  have h : ∑ i, G u i * F i u = 0 := by
    rw [← Matrix.mul_apply, z]; rfl
  rw [Matrix.mul_apply]
  simp only [dotMatrix, Matrix.diagonal_mul]
  conv => lhs; arg 2; ext i; rw [mul_left_comm]
  exact signed_sum_ne_zero e _ (fun i => mul_ne_zero (g _ _) (f _ _)) h

namespace PlanarRepresentative

variable {x y : OrderedBoundaryWeb p p}

private lemma aligned_of_empty (hp : p.boundary.n = 0) (s : x.BinaryColoring) (t : y.BinaryColoring) :
    SameEnds s t := by
  have h := (boundary_size _).trans hp

  rw [WebSector.aligned_iff, west_nil h, west_nil h, east_nil h, east_nil h]
  exact ⟨rfl, rfl⟩

private lemma realizesMatrix_one_ring (U : PlanarRepresentative p p x)
    (W : PlanarRepresentative p p y) (hp : p.boundary.n = 0)
    (n : Nat.card x.BinaryColoring * Nat.card y.BinaryColoring = 2) :
    ∃ F, U.RealizesMatrix W (-1) F ∧ ∀ i j, F i j ≠ 0 := by
  obtain ⟨I, _, ⟨D⟩⟩ := exists_circleBasis x y
  have ct : Fintype.card I = 1 := by
    let e : x.diagram.CompatiblePair y.diagram Bool ≃ (x.BinaryColoring × y.BinaryColoring) := {
      toFun w := (w.source, w.target)
      invFun w := ⟨w.1, w.2, (aligned_of_empty hp ..).1, (aligned_of_empty hp ..).2⟩
      left_inv _ := rfl
      right_inv _ := rfl
    }
    have h := Nat.card_congr (D.alignedColors.trans e)
    rw [Nat.card_prod, n, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool,
      Nat.card_eq_fintype_card] at h
    exact (Nat.pow_right_inj (a := 2) (by decide)).mp (by rwa [pow_one])
  have k := realizesMatrix_disk D U W hp
  rw [minDegree, ct, ← boundaryArity_eq_card, boundaryArity_self, hp] at k
  exact ⟨_, k, fun _ _ => D.cellMatrix_ne _ (aligned_of_empty hp ..)⟩

private lemma ring_step (hp : p.boundary.n = 0)
    (U : PlanarRepresentative p p x) (hx : CircleFree x)
    (V : PlanarRepresentative p p y) (e : y.BinaryColoring ≃ Bool) (h : V.RealizesMatrix V 2
        (dotMatrix e)) :
    U.RealizesParameter := by

  let u : x.BinaryColoring := hx.pairingEquiv.extend (fun _ => true)
  let : Nonempty x.BinaryColoring := ⟨u⟩
  let : Subsingleton x.BinaryColoring := ⟨fun _ _ => hx (aligned_of_empty hp ..)⟩
  have ct : Nat.card x.BinaryColoring * Nat.card y.BinaryColoring = 2 := by
    rw [Nat.card_unique, one_mul, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  obtain ⟨F, f, n⟩ := realizesMatrix_one_ring U V hp ct
  obtain ⟨G, g, m⟩ := realizesMatrix_one_ring V U hp ((mul_comm ..).trans ct)
  obtain ⟨I, _, ⟨D⟩⟩ := exists_circleBasis x x
  have zero : G * F = 0 := D.below (g.mul f).choose (by rw [D.minDegree_self hx]; norm_num)
  let M := G * (dotMatrix e * F)
  have ne : M u u ≠ 0 := dotted_composite_ne_zero e F G n m zero u
  have eq : (M u u)⁻¹ • M = 1 := by
    ext i j
    rw [Subsingleton.elim i u, Subsingleton.elim j u, Matrix.smul_apply,
      smul_eq_mul, inv_mul_cancel₀ ne, Matrix.one_apply, ite_eq_left rfl]
  have six := (h.mul h).mul h
  rw [dotMatrix_mul_self, Matrix.one_mul] at six
  have w : U.RealizesMatrix U 4 M := g.mul (six.mul f)
  unfold RealizesParameter
  rw [← eq]
  exact w.smul _

private lemma pair_bij (ea : a.size = 0) (eb : b.size = 2)
    {x : Web a b} {y : Web b a}
    (h : HasSmoothingType 0 .cup x.diagram) (k : HasSmoothingType 0 .cap y.diagram) :
    Bijective (fun s : (x.stack y).BinaryColoring => targetColor x 0 (leftColors s)) := by
  constructor
  · intro s t g
    have pair (v : List Bool) (l : v.length = 2) (d : Dyad 0 v) :
        v = List.replicate 2 (v[0]?.getD false) := by
      rcases v with _|⟨a,_|⟨b,_|_⟩⟩ <;> simp at l
      have e : a = b := by simpa using d.2
      rw [e]; rfl
    have eq (u : x.BinaryColoring) : rightBoundary u = List.replicate 2 (targetColor x 0 u) :=
      pair _ ((rightBoundary_length u).trans eb) (h.fits u).1
    dsimp only at g
    have same : rightBoundary (leftColors s) = rightBoundary (leftColors t) := by rw [eq,eq,g]
    apply stack_ext
    · exact h.thin ((WebSector.aligned_iff ..).mpr ⟨(west_nil ea _).trans (west_nil ea _).symm,
            same⟩)
    · rw [seam, seam] at same
      exact k.thin ((WebSector.aligned_iff ..).mpr ⟨same, (east_nil ea _).trans
            (east_nil ea _).symm⟩)
  · intro i
    have l : ([] : List Bool).length = a.size := ea.symm
    have r : [i, i].length = b.size := eb.symm
    have d : Dyad 0 [i, i] := ⟨le_rfl, rfl⟩
    obtain ⟨s, _, e⟩ := of_style h l r ⟨d, rfl⟩
    obtain ⟨t, f, _⟩ := of_style k r l ⟨d, rfl⟩

    exact ⟨glueColors s t (e.trans f.symm), by dsimp only; rw [leftColors_glueColors, targetColor, e]; rfl⟩

lemma realizesParameter_empty (H : GeneratorLayouts) (hp : p.boundary.n = 0)
    (U : PlanarRepresentative p p x) (hx : CircleFree x) :
    U.RealizesParameter := by
  let A : OrientedBoundary := ⟨2, fun i => changeShade i.val true⟩
  obtain ⟨q, w, t⟩ := hasDotRepresentative H A
  have sig : ConstantBoundaryColor true q.boundary :=
    w.symm ▸ (constantBoundaryColor_iff (A := A)).mpr fun _ => rfl
  have two : q.boundary.n = 2 := by rw [w]
  have d : Dyad 0 (orientedBoundaryColors q.boundary) := by rw [sig,two]; exact ⟨le_rfl,rfl⟩
  obtain ⟨B, len, ⟨y, h, F, _⟩, ⟨z, k, G, _⟩⟩ := turns_of_dyad d
  have eq : B = p.boundary := by
    apply blue_injective
    have : B.n = 0 := by omega
    rw [constantBoundaryColor_empty (s := true) this, constantBoundaryColor_empty (s := true) hp,
        this, hp]
  subst B
  have l := U.planarFramed.planarFeet.1
  obtain ⟨Y⟩ := thin l t.planarFeet h.thin F
  obtain ⟨V, f⟩ := t.install Y H
  obtain ⟨Z⟩ := thin t.planarFeet l k.thin G
  exact ring_step hp U hx (V.stack Z H)
    (Equiv.ofBijective _ (pair_bij ((boundary_size _).trans hp) ((boundary_size _).trans two) h k))
    (realizesMatrix_left H Z (f 0 (by rw [boundary_size, two]; decide)))

lemma exists_dot_realization (H : GeneratorLayouts) (hp : p.boundary.n = 0)
    {x : OrderedBoundaryWeb p q} (U : PlanarRepresentative p q x) (k : HasDotRepresentative q) :
    ∃ V : PlanarRepresentative p q x, V.RealizesFootDots ∧ V.RealizesParameter := by
  obtain ⟨W, w⟩ := k.install U H
  let Z := throughTangle U.planarFramed.planarFeet.1
  have t := realizesParameter_empty H hp Z (through_circleFree _)
  exact ⟨_, (realizesFootDots_stack Z H w).via (WebSector.stackLeftUnitor _),
      (t.stack W H).via (WebSector.stackLeftUnitor _)⟩

end PlanarRepresentative

end

end OAI.Geometry.Skein.SignedDisk.Generators
