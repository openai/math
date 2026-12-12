import OAI.Geometry.Skein.Khovanov.LeeDeformation
import OAI.Geometry.Skein.Lee.DiagramExchange
import OAI.Geometry.Skein.Projection.CrossingDiagram
import OAI.Geometry.Skein.SignedMovie.StateMeet

/-!
An ordering of the crossings identifies movie states with colored cube resolutions. Vertex signs
make this identification commute with the Lee differential.
-/

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Lee Lee.Complexes Projection Lee.Diagram Lee.BasedTangle
open scoped Classical _root_.Topology

variable {D : CrossingDiagram} {E : D.Realization} {b : Projection.Resolution}
  {f g : StrandColoring} {A B C : OrientedBoundary}

open Lee.Tangle Lee.Tangle.Boundary
namespace StateMeet

lemma left_meet {A B C : Boundary} {x : Boundary.Resolution A B} {y : Boundary.Resolution B C}
    (s t : (Boundary.compose x y).State) :
    (Boundary.components (meet s t)).1 = meet (Boundary.components s).1
      (Boundary.components t).1 := by
  ext i
  · cases i <;>rfl
  · cases i <;>rfl
  rfl

lemma right_meet {A B C : Boundary} {x : Boundary.Resolution A B} {y : Boundary.Resolution B C}
    (s t : (Boundary.compose x y).State) :
    (Boundary.components (meet s t)).2 = meet (Boundary.components s).2
      (Boundary.components t).2 := by
  ext i
  · cases i <;>rfl
  · cases i <;>rfl
  rfl

lemma leftBoundary_meet {m n} {x : Diagram.Resolution m n} (s t : x.State) :
    Diagram.sourceColors (meet s t) = Diagram.sourceColors s ⊓ Diagram.sourceColors t := by
  have e : Boundary.sourceColors (meet s t) = Boundary.sourceColors s ⊓ Boundary.sourceColors t :=
     funext fun i => by cases i <;>rfl
  change colorVector _ (Boundary.sourceColors _) = _
  rw [e];rfl

lemma rightBoundary_meet {m n} {x : Diagram.Resolution m n} (s t : x.State) :
    Diagram.targetColors (meet s t) = Diagram.targetColors s ⊓ Diagram.targetColors t := by
  have e : Boundary.targetColors (meet s t) = Boundary.targetColors s ⊓ Boundary.targetColors t :=
     funext fun i => by cases i <;>rfl
  change colorVector _ (Boundary.targetColors _) = _
  rw [e];rfl

lemma resolution_eq (k : Step A B) {t} (x y : (k.complex.gradedSum.resolution t).State) :
    Projection.crossingResolution k ⟨t,x⟩ = Projection.crossingResolution k ⟨t,y⟩ := by cases k <;> rfl

lemma recordsResolution_meet {k : Step A B} {t} {x y : (k.complex.gradedSum.resolution t).State} {c}
    (h : E.RecordsResolution b f (c, ⟨A, B, k, ⟨t, x⟩⟩))
    (u : E.RecordsResolution b g (c, ⟨A, B, k, ⟨t, y⟩⟩)) :
    E.RecordsResolution b (f⊓g) (c, ⟨A, B, k, ⟨t, meet x y⟩⟩) := by
  refine ⟨h.1.trans (resolution_eq k _ _), ?_, ?_⟩
  · refine (h.2.1.and u.2.1).mono fun a p => ⟨p.1.1, ?_⟩
    exact (congrArg₂ (·⊓·) p.1.2 p.2.2).trans (leftBoundary_meet _ _).symm
  refine (h.2.2.and u.2.2).mono fun a p => ⟨p.1.1, ?_⟩
  exact (congrArg₂ (·⊓·) p.1.2 p.2.2).trans (rightBoundary_meet _ _).symm

lemma recordsSteps_meet {W : Word A B} {t}
    {x y : (W.basedComplex.complex.gradedSum.resolution t).State}
    {s u : List (ℝ × LocalState)}
    (m : s.map Prod.snd = W.localStates ⟨t, x⟩)
    (n : u.map Prod.snd = W.localStates ⟨t, y⟩)
    (p : s.map Prod.fst = u.map Prod.fst)
    (h : ∀q ∈ s, E.RecordsResolution b f q)
    (i : ∀q ∈ u, E.RecordsResolution b g q) :
    ∃ v, List.map Prod.snd v = W.localStates ⟨t, meet x y⟩ ∧
         List.map Prod.fst v = List.map Prod.fst s ∧
         ∀ q ∈ v, E.RecordsResolution b (f⊓g) q := by
  induction W generalizing s u with
  | nil =>
      cases s <;> simp [Word.localStates] at m; exact ⟨[], by simp [Word.localStates]⟩
  | @cons A B C k z ih =>
    cases s <;> cases u <;> simp only [List.map, Word.localStates, List.cons.injEq, reduceCtorEq]
        at m n p
    rename_i r s a u
    rcases r with ⟨c, r⟩; rcases a with ⟨d, a⟩
    rcases p with ⟨rfl, p⟩
    rcases m with ⟨rfl, m⟩; rcases n with ⟨rfl, n⟩
    have w := recordsResolution_meet (h _ (List.mem_cons_self ..)) (i _ (List.mem_cons_self ..))
    obtain ⟨v, j, l, e⟩ := ih m n p (fun _ r => h _ (List.mem_cons_of_mem _ r))
       (fun _ r => i _ (List.mem_cons_of_mem _ r))

    refine ⟨(c, ⟨A, B, k, firstState (Y := z.basedComplex.complex) ⟨t, meet x y⟩⟩)::v,
        ?_, by simp[l], ?_⟩
    · rw [List.map_cons, Word.localStates]; exact congrArg (_ :: ·) (j.trans
        (congrArg z.localStates (Sigma.ext rfl (heq_of_eq (right_meet x y).symm))))
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · change E.RecordsResolution b (f⊓g) (c, ⟨A, B, k, ⟨t.1, (Boundary.components (meet x y)).1⟩⟩)
      erw [left_meet]; exact w
    exact e _ m

lemma state_eq_meet {l r : ℝ} {W : Word A B} {t}
    {x y z : (W.basedComplex.complex.gradedSum.resolution t).State}
    (h : E.Encodes l r W ⟨t, x⟩ b f) (g₁ : E.Encodes l r W ⟨t, y⟩ b g)
    (q : E.Encodes l r W ⟨t, z⟩ b (f⊓g)) :
    z = meet x y := by
  suffices (⟨t,z⟩:W.State) = ⟨t,meet x y⟩ from by simpa using this
  apply CrossingDiagram.Realization.Encodes.eq E q
  refine ⟨q.compatibleColoring, (congrArg₂ (·⊓·) h.left_eq g₁.left_eq).trans
      (leftBoundary_meet _ _).symm,
    (congrArg₂ (·⊓·) h.right_eq g₁.right_eq).trans (rightBoundary_meet _ _).symm, ?_⟩
  obtain ⟨s, m, d, a, H⟩ := h.exists_reading
  obtain ⟨u, n, w, c, J⟩ := g₁.exists_reading
  obtain ⟨v, i, hv, t⟩ :=
    recordsSteps_meet m n (d.eq_of_mem_iff w fun x => (a x).trans (c x).symm) H J
  exact ⟨v, i, hv.symm ▸ d, hv.symm ▸ a, t⟩

end StateMeet

end

end OAI.Geometry.Skein.SignedMovie

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Khovanov Lee
open Lee.Khovanov.ClosedTangles
open Matrix Finset
open scoped Classical

-- First, scale any set of columns by units.
namespace ColumnScaling
variable {R : ReferenceComplex} {P : ClosedComplex} {X : Khovanov.GradedBasis}
    (A : BasisMaps R P X) (u : X.Index → ℂ)

def rescale : BasisMaps R P X where
  shift := A.shift
  col i := u i • A.col i
  row i := (u i)⁻¹ • A.row i
  col_filtered i := Submodule.smul_mem _ _ (A.col_filtered i)
  row_filtered i := Submodule.smul_mem _ _ (A.row_filtered i)

lemma matrix_rescale : (rescale A u).matrix = A.matrix * diagonal u := by
  ext; simp [BasisMaps.matrix, rescale, Matrix.mul_diagonal, mul_comm]

lemma invMatrix_rescale :
    (rescale A u).inverseMatrix = diagonal (fun i => (u i)⁻¹) * A.inverseMatrix := by
  ext; simp [BasisMaps.inverseMatrix, rescale, Matrix.diagonal_mul]

lemma valid_rescale (h : A.AreInverses) (hu : ∀ i, u i ≠ 0) : (rescale A u).AreInverses := by
  constructor
  · rw [matrix_rescale, invMatrix_rescale, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal u),
        diagonal_mul_diagonal]
    simpa [hu, diagonal_one] using h.1
  rw [matrix_rescale, invMatrix_rescale, Matrix.mul_assoc,
      ← Matrix.mul_assoc A.inverseMatrix A.matrix, h.2,
      Matrix.one_mul, diagonal_mul_diagonal]
  simp [hu, diagonal_one]

end ColumnScaling

variable {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} {C : Cube G n}
    {T : NormalizedCube C} {P : ClosedComplex}

def leeEdgeCoeff (C : Cube G n) (i : Fin n) {r s} (x : C.StateLabel r) (y : C.StateLabel s) : ℂ :=
  if Cube.Step r s i then LeeFrobenius.diagonalSaddle (C.permutation s) (C.permutation r)
    (C.u i) x y else 0

structure CubeComparison (T : NormalizedCube C) (P : ClosedComplex) where
  vertexEquiv : P.gradedSum.Vertex ≃ Resolution n
  homologicalDegree_eq : ∀ t, P.gradedSum.h t = ((vertexEquiv t).card : ℤ) - T.negative
  quantumDegree_eq : ∀ t, P.gradedSum.q t = -(P.gradedSum.h t + (T.positive : ℤ) - T.negative)
  componentLabels : ∀ t, Complexes.Matching.Components (P.gradedSum.resolution t) (Equiv.refl EmptyEndpoints) (Orbit (C.permutation (vertexEquiv t)))
  phase : Resolution n → ℂ
  phase_ne_zero : ∀ r, phase r ≠ 0
  differential_eq (x y : P.States) :
    P.d x y = (phase (vertexEquiv x.1) / phase (vertexEquiv y.1)) *
      ∑ i : Fin n, Signs.edgeSign (vertexEquiv y.1) i * leeEdgeCoeff C i ((componentLabels x.1).loop x.2) ((componentLabels y.1).loop y.2)

namespace CubeComparison
variable (a : CubeComparison T P)

abbrev stateEquiv (t : P.gradedSum.Vertex) :
    (P.gradedSum.resolution t).State ≃ C.StateLabel (a.vertexEquiv t) :=
  Equiv.ofBijective ((a.componentLabels t).loop (U:=Bool)) <| ⟨
    fun _ _ e => (a.componentLabels t).coloring_ext (Subsingleton.elim ..) e,
    fun f => ⟨(a.componentLabels t).coloringEquiv _ (emptyColoring, f), (a.componentLabels t).loop_at _ _⟩⟩

abbrev CubeBasis := Σ t, C.StateLabel (a.vertexEquiv t)

abbrev basisEquiv : CubeBasis a ≃ C.State :=
  Equiv.sigmaCongr a.vertexEquiv (fun _ => Equiv.refl _)

lemma degree_eq (t) (x : C.StateLabel (a.vertexEquiv t)) :
    T.gr (a.basisEquiv ⟨t, x⟩) = (P.gradedSum.h t, P.gradedSum.q t + degree x -
        T.framingShift) := by
  apply Prod.ext
  · exact (a.homologicalDegree_eq _).symm
  change degree x - _ - _ = _
  simp only [a.quantumDegree_eq, a.homologicalDegree_eq]
  change degree x - (((a.vertexEquiv t).card : ℤ) - _ + _ - _) - _ = _
  abel

def unsignedColumns :=
  coloringBasisMaps (P := P) (X := T.reesComplex.toGradedBasis) a.componentLabels T.framingShift
    a.basisEquiv a.degree_eq

def signedColumns := ColumnScaling.rescale a.unsignedColumns (fun z : C.State => a.phase z.1)

lemma valid_signedColumns : a.signedColumns.AreInverses :=
  ColumnScaling.valid_rescale _ _ (coloringBasisMaps_inverse a.componentLabels)
    (fun _ => a.phase_ne_zero _)

lemma signedColumns_same_vertex {t} (x : (P.gradedSum.resolution t).State)
    (z : C.StateLabel (a.vertexEquiv t)) :
    a.signedColumns.matrix ⟨t, x⟩ ⟨a.vertexEquiv t, z⟩ = a.phase (a.vertexEquiv t) *
      LeeFrobenius.tensorBasisChange (C.permutation (a.vertexEquiv t)) (a.stateEquiv t x) z := by
  erw [signedColumns, ColumnScaling.matrix_rescale, mul_diagonal, mul_comm]
  congr 1
  change fromVac a.componentLabels (a.basisEquiv.symm (a.basisEquiv ⟨t, z⟩)).fst
      (a.basisEquiv.symm (a.basisEquiv ⟨t, z⟩)).snd ⟨t, x⟩ vacuumReference.state = _
  rw [a.basisEquiv.symm_apply_apply]
  simp only [fromVac, Matrix.of_apply, ↓reduceDIte]
  rfl

lemma signedColumns_other_vertex {t r} (e : a.vertexEquiv t ≠ r)
    (x : (P.gradedSum.resolution t).State) (z : C.StateLabel r) :
    a.signedColumns.matrix ⟨t, x⟩ ⟨r, z⟩ = 0 := by
  erw [signedColumns, ColumnScaling.matrix_rescale, mul_diagonal]
  obtain ⟨u, rfl⟩ := a.vertexEquiv.surjective r
  apply mul_eq_zero_of_left
  change fromVac a.componentLabels (a.basisEquiv.symm (a.basisEquiv ⟨u, z⟩)).fst
      (a.basisEquiv.symm (a.basisEquiv ⟨u, z⟩)).snd ⟨t, x⟩ vacuumReference.state = _
  rw [a.basisEquiv.symm_apply_apply]
  simp [fromVac, show u ≠ t from fun k => e (k ▸ rfl)]

lemma edge_mul_columns (r s : Resolution n) (i : Fin n) (x : C.StateLabel r) (y : C.StateLabel s) :
    ∑ z : C.StateLabel s, Signs.edgeSign s i * leeEdgeCoeff C i x z *
      LeeFrobenius.tensorBasisChange _ z y =
       ∑ z : C.StateLabel r, LeeFrobenius.tensorBasisChange _ x z * C.leeEdgeBlock i r s z y := by
  by_cases h : Cube.Step r s i
  · simp only [leeEdgeCoeff, ite_eq_left h, Cube.leeEdgeBlock, dite_eq_left h, Matrix.smul_apply,
      smul_eq_mul, mul_assoc, mul_left_comm _ (Signs.edgeSign s i) ((C.surgeryOfStep i h).leeSaddle _ _),
      ← Finset.mul_sum]
    exact congrArg (Signs.edgeSign s i * ·) (congrFun (congrFun (C.surgeryOfStep i h).leeSaddle_rel
          x) y)
  simp [leeEdgeCoeff, h, Cube.leeEdgeBlock]

lemma differential_commutes_block {t u} (x : (P.gradedSum.resolution t).State)
    (y : C.StateLabel (a.vertexEquiv u)) :
    ∑ z, P.d ⟨t, x⟩ ⟨u, z⟩ * a.signedColumns.matrix ⟨u, z⟩ ⟨a.vertexEquiv u, y⟩ =
    ∑ z, a.signedColumns.matrix ⟨t, x⟩ ⟨a.vertexEquiv t, z⟩ * T.reesComplex.d ⟨a.vertexEquiv t, z⟩
      ⟨a.vertexEquiv u, y⟩ := by
  let r := a.vertexEquiv t
  let s := a.vertexEquiv u
  have c (x y : ℂ) : a.phase r / a.phase s * x * (a.phase s * y) =
      a.phase r * (x * y) := by field_simp [a.phase_ne_zero]
  simp only [a.differential_eq, a.signedColumns_same_vertex]
  unfold r s at c
  simp_rw [c, mul_assoc (a.phase (a.vertexEquiv t)), ← Finset.mul_sum]

  suffices ∑ z, (∑ i, Signs.edgeSign (a.vertexEquiv u) i * leeEdgeCoeff C i (a.stateEquiv t x)
        (a.stateEquiv u z)) *
         LeeFrobenius.tensorBasisChange _ (a.stateEquiv u z) y =
       ∑ z : C.StateLabel (a.vertexEquiv t), LeeFrobenius.tensorBasisChange _ (a.stateEquiv t x) z * C.leeDifferential ⟨a.vertexEquiv t, z⟩ ⟨a.vertexEquiv u, y⟩ from
     congrArg (a.phase _ * ·) this
  simp_rw [Cube.leeDifferential, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact ((a.stateEquiv u).sum_comp
     (fun z => Signs.edgeSign (a.vertexEquiv u) i * leeEdgeCoeff C i (a.stateEquiv t x) z * LeeFrobenius.tensorBasisChange _ z y)).trans
       (edge_mul_columns _ _ i (a.stateEquiv t x) y)

lemma differential_commutes :
    P.d * a.signedColumns.matrix = a.signedColumns.matrix * T.reesComplex.d := by
  ext x z
  obtain ⟨t, x⟩ := x
  obtain ⟨r, z⟩ := z
  obtain ⟨u, rfl⟩ := a.vertexEquiv.surjective r
  erw [Matrix.mul_apply, Matrix.mul_apply]
  change ∑ y : P.States, _ = (∑ y : C.State, _)
  rw (transparency := .default) [Fintype.sum_sigma, Fintype.sum_sigma]
  rw [Finset.sum_eq_single_of_mem u (mem_univ _)
       (fun b _ e => Finset.sum_eq_zero (fun y _ => mul_eq_zero_of_right _
           (a.signedColumns_other_vertex (a.vertexEquiv.injective.ne e) y z)))]
  rw [Finset.sum_eq_single_of_mem (a.vertexEquiv t) (mem_univ _)
       (fun r _ e => Finset.sum_eq_zero (fun y _ => mul_eq_zero_of_left
         (a.signedColumns_other_vertex (Ne.symm e) x y) _))]
  exact a.differential_commutes_block x z

def chainEquiv : Realization vacuumReference P T.reesComplex where
  __ := a.signedColumns
  basisMaps_inverse := a.valid_signedColumns
  differential_eq := by rw [BasisMaps.inBasis, Matrix.mul_assoc, a.differential_commutes, ← Matrix.mul_assoc,
       a.valid_signedColumns.2, Matrix.one_mul]

end CubeComparison

end

end OAI.Geometry.Skein.SignedMovie

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Khovanov Lee Lee.Diagram
open Matrix Finset
open scoped Classical
variable {ι U : Type} {n : ℕ}

open Lee.Complexes

/-- Reordering crossings. -/
structure CrossingOrder (d : Diagram.CrossingOrder ι U) (n : ℕ) where
  crossing : Fin n → ι
  injective : Function.Injective crossing
  mem_iff : ∀ l, l ∈ d.crossings ↔ l ∈ Set.range crossing

namespace CrossingOrder
variable {d : Diagram.CrossingOrder ι U} (a : SignedMovie.CrossingOrder d n)
   {r s : Khovanov.Resolution n} {i : Fin n}

lemma mem (i : Fin n) : a.crossing i ∈ d.crossings := (a.mem_iff _).2 ⟨i, rfl⟩

lemma sum_eq (f : ι → ℤ) : ∑ x ∈ d.crossings, f x = ∑ i, f (a.crossing i) :=
  (Finset.sum_bij' (fun i _ => a.crossing i)
    (fun _ hx => ((a.mem_iff _).mp hx).choose)
    (fun i _ => a.mem i)
    (fun _ _ => mem_univ _)
    (fun i _ => a.injective (((a.mem_iff _).mp (a.mem i)).choose_spec))
    (fun x hx => ((a.mem_iff x).mp hx).choose_spec)
    (fun _ _ => rfl)).symm

def resolution (r : Khovanov.Resolution n) : ι → Bool :=
    fun l => decide (∃ i ∈ r, a.crossing i = l)

def vertex (b : ι → Bool) : Khovanov.Resolution n := univ.filter fun i => b (a.crossing i)

@[simp] lemma resolution_apply (r) (i) : a.resolution r (a.crossing i) = decide (i ∈ r) := by
  simp [resolution, a.injective.eq_iff]

lemma resolution_vertex (b) : Set.EqOn (a.resolution (a.vertex b)) b d.crossings := by
  intro l hl; obtain ⟨i, rfl⟩ := (a.mem_iff _).mp hl
  simp [vertex]

lemma resolution_eqOn : Set.EqOn (a.resolution r) (a.resolution s) d.crossings ↔ r = s := by
  refine ⟨fun h => Finset.ext fun i => ?_, fun e => e ▸ Set.eqOn_refl _ _⟩
  simpa using h (a.mem i)

lemma edge_iff_step :
    d.Edge (a.resolution r) (a.resolution s) (a.crossing i) ↔ Cube.Step s r i := by
  simp only [CrossingOrder.Edge, a.mem, resolution_apply, decide_eq_true_eq,
      decide_eq_false_iff_not, true_and]
  constructor
  · rintro ⟨n, m, e⟩
    refine ⟨n, Finset.ext fun j => ?_⟩
    by_cases h : j = i
    · simp [h, m]
    have t := e _ (a.mem j) (a.injective.ne h)
    simpa [h] using t.symm
  rintro ⟨n, x⟩
  refine ⟨n, x.symm ▸ Finset.mem_insert_self _ _, fun l hl u => ?_⟩
  obtain ⟨j, rfl⟩ := (a.mem_iff _).mp hl
  simp [x, a.injective.ne_iff.mp u]

def negativeCount := ∑ i, d.shift (a.crossing i)

lemma homologicalDegree_eq (r) :
    d.homologicalDegree (a.resolution r) = (r.card : ℤ) - a.negativeCount := by
  rw [CrossingOrder.homologicalDegree, a.sum_eq]
  simp [CrossingOrder.localDegree, homologicalShift, Finset.sum_sub_distrib, negativeCount]

lemma quantumDegree_eq (b) :
    d.quantumDegree b = -(d.homologicalDegree b + (n : ℤ) - a.negativeCount - a.negativeCount) := by
  rw [CrossingOrder.homologicalDegree, a.sum_eq, CrossingOrder.quantumDegree, a.sum_eq]; unfold quantumShift CrossingOrder.localDegree negativeCount
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const]
  simp
  ring

def position : ι → ℝ := Function.extend a.crossing (fun i => i.val) (fun _ => 0)

@[simp] lemma position_crossing (i) : a.position (a.crossing i) = (i.val : ℝ) :=
  a.injective.extend_apply ..

lemma injOn_position : Set.InjOn a.position d.crossings := by
  intro j hj x hx
  obtain ⟨i, rfl⟩ := (a.mem_iff _).mp hj
  obtain ⟨k, rfl⟩ := (a.mem_iff _).mp hx
  simp only [position_crossing, Nat.cast_inj]
  exact fun h => congrArg a.crossing (Fin.ext h)

def precedingNegatives (i : Fin n) := ∑ j, if j < i then d.shift (a.crossing j) else 0

lemma edgeSign_eq (r) (i) :
    χ (({d with position := a.position}).prefixDegree (a.resolution r) (a.position (a.crossing i))) =
      Signs.edgeSign r i * χ (a.precedingNegatives i) := by
  rw [CrossingOrder.prefixDegree]
  change χ (∑ x ∈ d.crossings, if a.position x < _ then d.localDegree (a.resolution r) x else 0) = _
  rw [a.sum_eq]

  have u (p : Prop) [Decidable p] (x y : ℤ) :
      (if p then x-y else 0) = (if p then x else 0) - (if p then y else 0) := by
     split <;> simp
  simp only [CrossingOrder.localDegree, homologicalShift, a.position_crossing, Nat.cast_lt,
      Fin.val_fin_lt, resolution_apply, decide_eq_true_eq,
      u, Finset.sum_sub_distrib, ← ite_and]
  have e : ∀ j, j < i ∧ j ∈ r ↔ j ∈ r.filter (· < i) :=
    by intro j; simp [and_comm]
  simp_rw [e]
  simp [Signs.edgeSign, sub_eq_add_neg, precedingNegatives, χ, zpow_add₀, -Finset.mem_filter,
      ←inv_zpow]

def shiftParity (r) := ∑ j, d.localDegree (a.resolution r) (a.crossing j) * a.precedingNegatives j

lemma shiftParity_step (h : Cube.Step s r i) :
    a.shiftParity s = a.shiftParity r + a.precedingNegatives i := by
  have e (j : Fin n) : d.localDegree (a.resolution s) (a.crossing j) =
      d.localDegree (a.resolution r) (a.crossing j) + if i = j then 1 else 0 := by
    simpa [a.injective.eq_iff] using CrossingOrder.edge_up (a.edge_iff_step.mpr h) _ (a.mem j)
  simp [shiftParity, e, add_mul, Finset.sum_add_distrib]

def permutationParity (r) := d.koszulExponent (a.resolution r) a.position

/-- (-1) to number of shifted interchanges plus correction for the unshifted sign in `Cube`. -/
def phase (r : Khovanov.Resolution n) : ℂ := χ (a.permutationParity r) * χ (a.shiftParity r)

lemma phase_ne_zero (r) : a.phase r ≠ 0 := by
  unfold phase χ; exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num))

lemma phase_base (h : d.base (a.resolution r)) : a.phase r = 1 := by
  have : a.shiftParity r = 0 := Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (h _ (a.mem _)) _
  simp [phase, permutationParity, this, h]

lemma phase_edge (st : d.strict) (h : Cube.Step s r i) :
    χ (d.prefixDegree (a.resolution r) (d.position (a.crossing i))) =
       a.phase s / a.phase r * Signs.edgeSign r i := by
  have e := CrossingOrder.koszulExponent_edge st _ a.injOn_position (a.edge_iff_step.mpr h)
  rw [a.edgeSign_eq] at e
  have u := congrArg (χ (a.permutationParity r)*χ (a.permutationParity s)*χ (a.shiftParity r)* ·) e
  rw [div_mul_eq_mul_div, eq_div_iff (a.phase_ne_zero _)]; unfold phase
  rw [a.shiftParity_step h, χ_add]
  unfold permutationParity at *
  linear_combination
    u - (χ (d.prefixDegree (a.resolution r) (d.position (a.crossing i))) * χ (d.koszulExponent (a.resolution r) a.position)*χ (a.shiftParity r)) *
        (χ_flat (d.koszulExponent (a.resolution s) a.position)) +
        (χ (a.shiftParity r)*χ (d.koszulExponent (a.resolution s) a.position)*χ (a.precedingNegatives i)*Signs.edgeSign r i) *
        (χ_flat (d.koszulExponent (a.resolution r) a.position))

end CrossingOrder

end

end OAI.Geometry.Skein.SignedMovie

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Khovanov Lee Lee.Complexes Lee.Diagram Lee.BasedTangle
open Lee.Khovanov.ClosedTangles
open scoped Classical

variable {ι U G : Type} [Fintype G] [DecidableEq G] {n : ℕ} {C : Cube G n}
   {X : BasedComplex emptyBoundary.basedBoundary emptyBoundary.basedBoundary}

structure StateCoordinates (C : Cube G n)
    (d : Diagram.CrossingOrder ι U) extends SignedMovie.CrossingOrder d n where
  coloring (r : Khovanov.Resolution n) (x : C.StateLabel r) : U → Bool
  coloring_inf {r} (x y : C.StateLabel r) : coloring r (x⊓y) = coloring r x ⊓ coloring r y
  coloring_eqOn_iff {r s} (x : C.StateLabel r) (y : C.StateLabel s) :
    Set.EqOn (coloring r x) (coloring s y) d.visibleArcs ↔ liftLabel _ x = liftLabel _ y
  edgeWeight_eq {r s i} (h : Cube.Step s r i) {x : C.StateLabel r} {y : C.StateLabel s} :
    liftLabel _ x = liftLabel _ y → d.edgeLabel (crossing i) (coloring r x) = liftLabel _ x (C.u i)

namespace StateCoordinates
variable {d : Diagram.CrossingOrder ι U} (L : StateCoordinates C d) (P : StateLabeling X ι U)

def Corresponds (i : X.complex.States) {r} (x : C.StateLabel r) :=
    P i (L.resolution r) (L.coloring r x)

structure Complete : Prop where
  stateRelations : CubePresentation d P
  distinctPositions : d.strict
  exists_state {r} (x : C.StateLabel r) : ∃ i, L.Corresponds P i x
  exists_cubeState (i : X.complex.States) : ∃ r x, L.Corresponds P i (r := r) x
  preserves_meet {t : X.complex.gradedSum.Vertex} {x y z : (X.complex.gradedSum.resolution t).State}
      {b : ι → Bool} {f g} :
    P ⟨t, x⟩ b f → P ⟨t, y⟩ b g → P ⟨t, z⟩ b (f ⊓ g) → z = StateMeet.meet x y

namespace Complete
variable {L P}
variable {r s : Khovanov.Resolution n} {i j : X.complex.States}
variable (p : Complete L P)

include p

lemma vertex_eq_iff {x : C.StateLabel r} {y : C.StateLabel s}
    (h : L.Corresponds P i x) (u : L.Corresponds P j y) : i.1 = j.1 ↔ r = s :=
  (p.stateRelations.vertex_iff h u).trans L.resolution_eqOn

lemma state_eq_iff {x y : C.StateLabel r} (h : L.Corresponds P i x) (u : L.Corresponds P j y) :
    i = j ↔ x = y :=
  (p.stateRelations.state_iff h u ((p.vertex_eq_iff h u).2 rfl)).trans
    ((L.coloring_eqOn_iff _ _).trans (liftLabel_separates _).eq_iff)

def constantState (z : X.complex.gradedSum.Vertex) : X.complex.States :=
    ⟨z, { L := fun _ => true, R := fun _ => true, inside := fun _ => true,
          agrees := fun q => by cases X.complex.gradedSum.resolution z |>.strands q <;> cases q <;>rfl }⟩

def resolution (z : X.complex.gradedSum.Vertex) := (p.exists_cubeState (constantState z)).choose

lemma resolution_eq {x : C.StateLabel r} (h : L.Corresponds P i x) : p.resolution i.1 = r :=
    let hp := (p.exists_cubeState (constantState i.1)).choose_spec.choose_spec
    (p.vertex_eq_iff hp h).mp rfl

def vertexEquiv : X.complex.gradedSum.Vertex ≃ Khovanov.Resolution n :=
    Equiv.ofBijective p.resolution <| by
      constructor
      · exact fun _ _ h => (p.vertex_eq_iff
          (p.exists_cubeState (constantState _)).choose_spec.choose_spec
          (p.exists_cubeState (constantState _)).choose_spec.choose_spec).mpr h
      intro s
      obtain ⟨i, h⟩ := p.exists_state (r := s) (fun _ => true)
      exact ⟨_, p.resolution_eq h⟩

variable {t : X.complex.gradedSum.Vertex}

lemma exists_corresponding (x : (X.complex.gradedSum.resolution t).State) :
    ∃ y : C.StateLabel (p.vertexEquiv t), L.Corresponds P ⟨t, x⟩ y := by
  obtain ⟨r, y, e⟩ := p.exists_cubeState ⟨t, x⟩
  have h : p.vertexEquiv t = r := p.resolution_eq e; subst r
  exact ⟨y, e⟩

def stateEquiv (t : X.complex.gradedSum.Vertex) :
    (X.complex.gradedSum.resolution t).State ≃ C.StateLabel (p.vertexEquiv t) :=
  Equiv.ofBijective (fun x => (p.exists_corresponding x).choose) <| by
    constructor
    · intro x y h
      have e :=
        (p.state_eq_iff (p.exists_corresponding x).choose_spec
            (p.exists_corresponding y).choose_spec).mpr h
      simpa using e
    intro y
    obtain ⟨⟨z, x⟩, h⟩ := p.exists_state y
    have e : p.vertexEquiv z = p.vertexEquiv t := p.resolution_eq h
    have := p.vertexEquiv.injective e; subst z
    exact ⟨x, (p.state_eq_iff (p.exists_corresponding x).choose_spec h).mp rfl⟩

lemma corresponds_stateEquiv (x : (X.complex.gradedSum.resolution t).State) :
    L.Corresponds P ⟨t, x⟩ (p.stateEquiv _ x) :=
  (p.exists_corresponding x).choose_spec

lemma stateEquiv_meet (x y : (X.complex.gradedSum.resolution t).State) :
    p.stateEquiv _ (StateMeet.meet x y) = p.stateEquiv _ x ⊓ p.stateEquiv _ y := by
  obtain ⟨z, hz⟩ := (p.stateEquiv _).surjective (p.stateEquiv _ x ⊓ p.stateEquiv _ y)
  refine (congrArg (p.stateEquiv _) (p.preserves_meet (p.corresponds_stateEquiv x)
        (p.corresponds_stateEquiv y) ?_).symm).trans hz
  rw [← L.coloring_inf, ←hz]; exact p.corresponds_stateEquiv z

omit p in

lemma leeEdgeCoeff_eq {i : Fin n} {x : C.StateLabel r} {y : C.StateLabel s} (h : Cube.Step s r i) :
    leeEdgeCoeff C i y x = if liftLabel _ x = liftLabel _ y then leeRoot
      (d.edgeLabel (L.crossing i) (L.coloring r x)) else 0 := by
  rw [leeEdgeCoeff, ite_eq_left h, LeeFrobenius.diagonalSaddle, Matrix.of_apply]
  split
  · rename_i e; rw [L.edgeWeight_eq h e]
  rfl

lemma differential_edge {k : Fin n} {x : C.StateLabel r} {y : C.StateLabel s}
    (h : L.Corresponds P i x) (g : L.Corresponds P j y)
    (e : liftLabel _ x = liftLabel _ y) (t : Cube.Step s r k) :
    X.complex.d j i = (L.phase s / L.phase r) * (Signs.edgeSign r k * leeEdgeCoeff C k y x) := by
  rw [p.stateRelations.differential_entry h g ((L.coloring_eqOn_iff ..).2 e)
      (L.edge_iff_step.mpr t),
      L.phase_edge p.distinctPositions t, leeEdgeCoeff_eq (L := L) t, ite_eq_left e, mul_assoc]

lemma differential_eq_sum {x : C.StateLabel r} {y : C.StateLabel s}
    (h : L.Corresponds P i x) (g : L.Corresponds P j y) :
    X.complex.d j i = (L.phase s / L.phase r) * ∑ k, Signs.edgeSign r k * leeEdgeCoeff C k y x := by
  by_cases t : (liftLabel _ x = liftLabel _ y) ∧ ∃k, Cube.Step s r k

  · obtain ⟨e, k, s⟩ := t
    rw [p.differential_edge h g e s, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    intro l _ ne
    rw [leeEdgeCoeff, ite_eq_right, mul_zero]
    intro k'
    have v := s.2.symm ▸ (k'.2.symm ▸ Finset.mem_insert_self l r)
    exact ((Finset.mem_insert.mp v).elim ne k'.1)
  rw [Finset.sum_eq_zero, mul_zero]
  · by_contra ne
    obtain ⟨u, l, w⟩ := p.stateRelations.edge h g ne
    obtain ⟨k, rfl⟩ := (L.mem_iff _).mp w.1
    exact t ⟨(L.coloring_eqOn_iff ..).1 u, k, L.edge_iff_step.mp w⟩
  intro k _
  simp only [leeEdgeCoeff, LeeFrobenius.diagonalSaddle, Matrix.of_apply]
  split_ifs with e a
  · exact (t ⟨a, k, e⟩).elim
  all_goals exact mul_zero _

def componentLabels (t) :=
  (StateMeet.exists_componentEquiv (.refl EmptyEndpoints) (p.stateEquiv t) p.stateEquiv_meet).choose

lemma componentLabels_eq (x : (X.complex.gradedSum.resolution t).State) :
    (p.componentLabels t).loop x = p.stateEquiv t x :=
  (StateMeet.exists_componentEquiv (.refl EmptyEndpoints) (p.stateEquiv t)
      p.stateEquiv_meet).choose_spec _

lemma degrees_eq (z : X.complex.gradedSum.Vertex) :
    X.complex.gradedSum.h z = ((p.vertexEquiv z).card : ℤ) - L.negativeCount ∧
    X.complex.gradedSum.q z = -(X.complex.gradedSum.h z + (n : ℤ) - L.negativeCount -
        L.negativeCount) := by
  have h : L.Corresponds P (constantState z) _ := p.corresponds_stateEquiv (constantState z).2
  obtain ⟨e, i⟩ := p.stateRelations.value h
  exact ⟨e.trans (L.homologicalDegree_eq _), i.trans ((L.quantumDegree_eq _).trans (by rw [←e];rfl))⟩

variable (T : NormalizedCube C) (minus : L.negativeCount = T.negative)

def comparison (minus : L.negativeCount = T.negative) : CubeComparison T X.complex where
  vertexEquiv := p.vertexEquiv
  homologicalDegree_eq i := (p.degrees_eq i).1.trans (by rw [minus])
  quantumDegree_eq i := (p.degrees_eq i).2.trans (by rw [minus]; have := T.crossingCount_eq; omega)
  componentLabels := p.componentLabels
  phase := L.phase
  phase_ne_zero := L.phase_ne_zero
  differential_eq x y := by
    rw [p.componentLabels_eq, p.componentLabels_eq]
    exact p.differential_eq_sum (p.corresponds_stateEquiv _) (p.corresponds_stateEquiv _)

lemma represents_state (x : (X.complex.gradedSum.resolution t).State) :
    P ⟨t, x⟩ (L.resolution (p.vertexEquiv t)) (L.coloring (p.vertexEquiv t)
        ((p.componentLabels t).loop x)) := by
  rw [p.componentLabels_eq]; exact p.corresponds_stateEquiv _

lemma phase_initial :
    L.phase (p.vertexEquiv X.baseState.val.1) = 1 :=
  L.phase_base (p.stateRelations.base (p.represents_state X.baseState.val.2))

end Complete
end StateCoordinates

end

end OAI.Geometry.Skein.SignedMovie

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Khovanov Lee Projection
open Lee.BasedTangle Lee.Diagram Lee.Khovanov.ClosedTangles
open scoped Classical
variable {D : CrossingDiagram} {E : D.Realization}
variable {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} {C : Cube G n} {T : NormalizedCube C}

def crossingData (D : CrossingDiagram) : Diagram.CrossingOrder PointPair Space where
  crossings := D.crossings
  visibleArcs := D.offCrossings
  position := 0
  shift j := if D.crossingSign j then 1 else 0
  edgeLabel := D.charge

structure IsResolutionColoring (D : CrossingDiagram) (b : Projection.Resolution)
    (f : Space → Bool) :
    Prop where
  continuousOn : ContinuousOn f D.offCrossings
  follows : ∀ i ∈ D.crossings, D.RespectsResolution f b i

structure ColoredDiagram (D : CrossingDiagram) (T : NormalizedCube C) extends StateCoordinates C
    (crossingData D) where
  negativeCount_eq : toCrossingOrder.negativeCount = T.negative
  colors_resolution (r) (x : C.StateLabel r) : IsResolutionColoring D (toCrossingOrder.resolution r) (coloring r x)
  represents_coloring {b f} : IsResolutionColoring D b f →
     ∃ r, ∃ x : C.StateLabel r, Set.EqOn b (toCrossingOrder.resolution r) D.crossings ∧ Set.EqOn f (coloring r x) D.offCrossings

def ContainsDiagram (E : D.Realization) (l r : ℝ) := ∀ p ∈ E.curve.support, p.1 ∈ Set.Icc l r

namespace ContainsDiagram
variable {l r : ℝ} (h : ContainsDiagram E l r)

include h in
lemma crossings_eq : (E.strip l r).crossings = D.crossings := by
  ext ⟨v, w⟩;exact E.mem_strip_crossings.trans ⟨And.left, fun i => ⟨i, h _ (E.mapsTo_curve (E.crossing_iff.mp i).1)⟩⟩

include h in
lemma regularPart_eq : (E.strip l r).visibleArcs = D.offCrossings :=
  Set.ext fun _ => ⟨And.left, fun i => ⟨i, h _ (E.mapsTo_curve i.1)⟩⟩

variable (a : ColoredDiagram D T)

def coordinates (h : ContainsDiagram E l r) : StateCoordinates C (E.strip l r) where
  crossing := a.crossing
  injective := a.injective
  mem_iff k := by rw [h.crossings_eq]; exact a.mem_iff _
  coloring := a.coloring
  coloring_inf := a.coloring_inf
  coloring_eqOn_iff x y := by rw [h.regularPart_eq]; exact a.coloring_eqOn_iff x y
  edgeWeight_eq := a.edgeWeight_eq

include h in
lemma coloring_iff {b f} : E.CompatibleColoring l r b f ↔ IsResolutionColoring D b f := by
  constructor
  · exact fun ⟨hc, hu⟩ => ⟨h.regularPart_eq ▸ hc, h.crossings_eq ▸ hu⟩
  intro v
  refine ⟨?_, ?_⟩
  · rw [h.regularPart_eq]; exact v.continuousOn
  rw [h.crossings_eq]; exact v.follows

variable {x : Word emptyBoundary emptyBoundary}

lemma complete (e : E.StateCorrespondence l r x) :
    StateCoordinates.Complete (X := x.basedComplex) (h.coordinates a) (E.Encodes l r x) := by
  refine ⟨e.sign, e.strict, fun y => e.exists_state (h.coloring_iff.mpr (a.colors_resolution _ y)),
     fun i => ?_, StateMeet.state_eq_meet⟩
  obtain ⟨b, f, j⟩ := e.exists_coloring i
  obtain ⟨r, y, c, d⟩ := a.represents_coloring (h.coloring_iff.mp j.compatibleColoring)
  exact ⟨r, y, j.congr E e.readings
    (h.regularPart_eq.symm ▸ d) (h.crossings_eq.symm ▸ c)⟩

def comparison (e : E.StateCorrespondence l r x) (h : ContainsDiagram E l r) :
    CubeComparison T x.basedComplex.complex :=
    (h.complete a e).comparison T a.negativeCount_eq

def presentation (e : E.StateCorrespondence l r x) (h : ContainsDiagram E l r) :
    Khovanov.ClosedTangles.RealizedComplex T.reesComplex :=
    ⟨x, (h.comparison a e).chainEquiv⟩

end ContainsDiagram

end

end OAI.Geometry.Skein.SignedMovie
