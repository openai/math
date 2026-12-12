import OAI.Geometry.Skein.Khovanov.Saddle
import OAI.Geometry.Skein.LasagnaModule

/-!
Signed saddles between resolutions give the Khovanov differential. Crossing counts and the framing
shift determine the normalized bigrading and the degrees of dot operators.
-/

/-! ## The geometric Khovanov cube, using permutation resolutions -/

namespace OAI.Geometry.Skein.Khovanov

open Function Equiv Equiv.Perm Matrix Finset
open scoped BigOperators Matrix
noncomputable section

/-- R contains exactly the crossings switched to the 1 resolution. -/
abbrev Resolution (n : ℕ) := Finset (Fin n)

structure Cube (G : Type) [Fintype G] [DecidableEq G] (n : ℕ) where
  u : Fin n → G
  v : Fin n → G
  permutation : Resolution n → Perm G
  surgery : ∀ i (a : Resolution n), i ∉ a→ OrbitSurgery (permutation a) (permutation (insert i a)) (u i) (v i)

variable {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} (C : Cube G n)
namespace Signs
variable {r : Resolution n} {i j : Fin n}

def edgeSign (r : Resolution n) (i : Fin n) : ℂ := (-1)^ (r.filter (· < i)).card

lemma from_before (a : i ∉ r) (e : i < j) : edgeSign (insert i r) j = -edgeSign r j := by
  rw [edgeSign, edgeSign, Finset.filter_insert, ite_eq_left e, Finset.card_insert_of_notMem ?_, pow_succ]; simp; simp [a]

lemma from_after (e : i ≤ j) : edgeSign (insert j r) i = edgeSign r i := by
  rw [edgeSign, Finset.filter_insert, ite_eq_right (not_lt.mpr e), edgeSign]

lemma switched (a : i ∉ r) (b : j ∉ r) (k : i ≠ j) :
    edgeSign (insert i r) j * edgeSign r i = -(edgeSign (insert j r) i * edgeSign r j) := by
  rcases lt_or_gt_of_ne k with h|h
  · rw [from_before a h, from_after h.le]; ring
  rw [from_before b h, from_after h.le]; ring

end Signs
namespace Cube
open Signs

abbrev StateLabel (r : Resolution n) := Label (C.permutation r)

abbrev State := (r : Resolution n) × C.StateLabel r

abbrev BlockMatrix (r s : Resolution n) := Mx (C.StateLabel r) (C.StateLabel s)

abbrev End := Mx C.State C.State

def block (r s : Resolution n) (M : C.End) : C.BlockMatrix r s :=
  M.submatrix (Sigma.mk r) (Sigma.mk s)

lemma block_ext {M N : C.End} (p : ∀ r s : Resolution n, C.block r s M = C.block r s N) : M = N :=
  Matrix.ext fun ⟨r, x⟩ ⟨s, y⟩ => Matrix.ext_iff.mpr (p r s) x y

lemma block_mul (r s) (M N : C.End) :
    C.block r s (M*N)=∑ v : Resolution n, (C.block r v M) * (C.block v s N) := by
  apply Matrix.ext; intro i j; unfold block; rw [submatrix_apply, Matrix.mul_apply, Fintype.sum_sigma]; simp only [Matrix.sum_apply, Matrix.mul_apply, submatrix_apply]

def assemble (f : (r s : Resolution n)→ C.BlockMatrix r s) : C.End :=
  Matrix.of fun ⟨r, x⟩ ⟨s, y⟩ => f r s x y

@[simp] lemma block_build (r s : Resolution n) (f) : C.block r s (C.assemble f) = f r s := rfl

variable {r s w : Resolution n}

omit C in
-- Convenient tests of edges.
abbrev Step (r s : Resolution n) (i : Fin n) := i ∉ s ∧ r = insert i s

lemma surgeryOfStep (i) (p : Step r s i) :
    OrbitSurgery (C.permutation s) (C.permutation r) (C.u i) (C.v i) :=
  p.2.symm ▸ C.surgery i s p.1

/-- Prescribed sign for the `h`-differential. -/
def edgeBlock (i : Fin n) (r s : Resolution n) : C.BlockMatrix r s :=
  if p : Step r s i then edgeSign s i • (C.surgeryOfStep i p).saddle 0 else 0

def edgeMap (i) := C.assemble (edgeBlock C i)

def differential := ∑ i, C.edgeMap i

lemma block_edgeMap {i} : block C r s (C.edgeMap i) = C.edgeBlock i r s := rfl

lemma pathBlock (i j : Fin n) (h : Step w s i) (k : Step r w j) :
    C.block r s (C.edgeMap j * C.edgeMap i) = (edgeSign w j*edgeSign s i) •
      ((C.surgeryOfStep j k).saddle 0*(C.surgeryOfStep i h).saddle 0) := by
  rw [block_mul, sum_eq_single w, block_edgeMap, block_edgeMap, edgeBlock, edgeBlock,
      dite_eq_left h, dite_eq_left k, Matrix.smul_mul, Matrix.mul_smul, mul_smul]
  · intro t u v; rw [block_edgeMap (C := C) (r := t), edgeBlock, dite_eq_right (fun e => v (e.2.trans h.2.symm)), Matrix.mul_zero]
  intro t; exact (t (mem_univ _)).elim

lemma no_pathBlock (i j : Fin n) (e : ¬ ∃ w, Step w s i ∧ Step r w j) :
    C.block r s (C.edgeMap j*C.edgeMap i) = 0 := by
  rw [block_mul]; refine Finset.sum_eq_zero fun w _ => ?_; rw [block_edgeMap, block_edgeMap]; unfold edgeBlock
  split_ifs with f g g <;> first | rw [Matrix.zero_mul] | rw [Matrix.mul_zero] | exact (e ⟨w,g,f⟩).elim

omit C in
lemma exchange (i j : Fin n) (h : Step w s i) (k : Step r w j) :
    i ≠ j ∧ Step (insert j s) s j ∧ Step r (insert j s) i := by
  rcases k with ⟨m, rfl⟩; rcases h with ⟨a, rfl⟩; simp only [mem_insert, not_or] at m; exact
    ⟨Ne.symm m.1, ⟨m.2, rfl⟩, ⟨by simp [Ne.symm m.1, a], Finset.insert_comm j i s⟩⟩

lemma anticommute (i j : Fin n) : C.edgeMap j * C.edgeMap i = -(C.edgeMap i * C.edgeMap j) := by
  apply C.block_ext; intro r s; rw [block, block, submatrix_neg]; change C.block r s (C.edgeMap j*C.edgeMap i) = -(C.block r s (C.edgeMap i*C.edgeMap j))
  by_cases m : ∃ w, Step w s i ∧ Step r w j; swap
  · rw [no_pathBlock C i j m, no_pathBlock C j i (fun h => ?_), neg_zero]; obtain ⟨w, h, g⟩ := h
    exact m ⟨insert i s, (exchange j i h g).2⟩
  obtain ⟨w, h, g⟩ := m; obtain ⟨d, H, K⟩ := exchange i j h g
  rw [C.pathBlock i j h g, C.pathBlock j i H K, OrbitSurgery.SaddleComposition.square (C.surgeryOfStep i h)
      (C.surgeryOfStep j g) (C.surgeryOfStep j H) (C.surgeryOfStep i K),
    show w = (insert i s) from h.2, Signs.switched h.1 H.1 d, neg_smul]

lemma square : C.differential*C.differential = 0 := by
  have m : C.differential*C.differential = -(C.differential*C.differential) := by
    unfold differential
    rw (occs := .pos [1]) [Matrix.mul_sum]
    conv_rhs => rw [Matrix.sum_mul]
    simp only [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => anticommute C i j
  -- Use characteristic zero.
  have h : (2:ℂ) • (C.differential*C.differential)=0 := by rw [two_smul _]; rw (occs:=.pos [1]) [m]; rw [neg_add_cancel]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

lemma differential_support (s w) (x : C.StateLabel s) (z : C.StateLabel w)
    (e : C.differential ⟨s, x⟩ ⟨w, z⟩ ≠ 0) :
    s.card = w.card+1 ∧ OrbitLabels.degree (C.permutation s) x = OrbitLabels.degree
      (C.permutation w) z+1 := by
  rw [differential, Matrix.sum_apply] at e
  obtain ⟨i, _, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  change C.edgeBlock i s w x z ≠ 0 at d
  unfold edgeBlock at d; split_ifs at d with m; swap; exact (d rfl).elim
  rw [Matrix.smul_apply, smul_eq_mul] at d
  exact ⟨m.2 ▸ Finset.card_insert_of_notMem m.1, OrbitLabels.saddle_q _ z x
      (right_ne_zero_of_mul d)⟩

open OrbitLabels

def dotBlock (k : G) (r s : Resolution n) : C.BlockMatrix r s :=
  if e : r = s then e.symm ▸ (dot (C.permutation s) k 0) else 0

def dotMatrix (k : G) := assemble C (dotBlock C k)

lemma dot_step (k : G) (r) : block C r r (dotMatrix C k) = dot (C.permutation r) k 0 := by
  unfold dotMatrix; rw [block_build, dotBlock, dite_eq_left rfl]

lemma dot_drop (k : G) (h : r ≠ s) : block C r s (dotMatrix C k) = 0 := by
  unfold dotMatrix; rw [block_build, dotBlock, dite_eq_right h]

lemma dot_support (k : G) (s w) (x : C.StateLabel s) (z : C.StateLabel w)
    (e : C.dotMatrix k ⟨s, x⟩ ⟨w, z⟩ ≠ 0) :
    s = w ∧ OrbitLabels.degree (C.permutation s) x = OrbitLabels.degree (C.permutation w) z+2 := by
  change C.block s w (C.dotMatrix k) x z ≠ 0 at e
  by_cases m : s = w; subst s; exact ⟨rfl, dot_q k _ _ (dot_step C k _ ▸ e)⟩
  exact (e (Matrix.ext_iff.mpr (dot_drop C k m) x z)).elim

lemma dot_commute (k : G) : dotMatrix C k*C.differential = C.differential*dotMatrix C k := by
  unfold differential; rw [Matrix.mul_sum, Matrix.sum_mul]; apply Finset.sum_congr rfl; intro i _
  apply block_ext; intro r s
  rw [block_mul, block_mul C]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single s, block_edgeMap, dot_step, dot_step]; unfold edgeBlock
  split_ifs with e
  · rw [Matrix.mul_smul, Matrix.smul_mul, spot_saddle]
  · rw [Matrix.zero_mul, Matrix.mul_zero]
  all_goals first | (intro x a b; rw [dot_drop C k ?_]; first | (rw [Matrix.zero_mul]; exact Ne.symm b) | (rw [Matrix.mul_zero]; exact b)) | (intro m; exact (m (mem_univ _)).elim)

end Cube

end

end OAI.Geometry.Skein.Khovanov

/-! ## Kh group formulas -/

namespace OAI.Geometry.Skein.Khovanov

open Function Equiv Equiv.Perm Matrix Finset
open scoped BigOperators Matrix DirectSum
noncomputable section

variable {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} (C : Cube G n)

structure NormalizedCube (C : Cube G n) where
  positive : ℕ
  negative : ℕ
  crossingCount_eq : positive+negative = n
  framingShift : ℤ

variable {C}
namespace NormalizedCube
variable (T : NormalizedCube C)

/-- Quantum degree of label is computed *already* in gl₂ opposite convention. -/
def gr (w : C.State) : Bidegree :=
  let h : ℤ := (w.fst.card : ℤ)-T.negative
  let q : ℤ := OrbitLabels.degree _ w.snd - (h+(T.positive : ℤ)-(T.negative : ℤ)) - T.framingShift
  (h, q)

abbrev dShift : Bidegree := (1, 0)

abbrev qDot : Bidegree := (0, 2)

lemma degree_boundary (c e : C.State) (h : C.differential c e ≠ 0) : gr T c = gr T e+dShift := by
  obtain ⟨x, y⟩ := C.differential_support c.1 e.1 c.2 e.2 h
  dsimp only [gr, dShift, Prod.mk_add_mk]; rw [x, y]; simp only [Nat.cast_add, Nat.cast_one]; ext <;> dsimp only <;> omega

lemma degree_dot (k : G) (c e : C.State) (h : C.dotMatrix k c e ≠ 0) : gr T c = gr T e+qDot := by
  obtain ⟨x, y⟩ := C.dot_support k c.1 e.1 c.2 e.2 h; dsimp only [gr, qDot, Prod.mk_add_mk]
  have m : c.fst.card = e.fst.card := congrArg Finset.card x
  apply Prod.ext <;> dsimp only <;> omega

abbrev Space (C : Cube G n) := C.State → ℂ
/-- Homogeneous subspace of chain group representation. -/
def gradedSpace (j : Bidegree) : Submodule ℂ (Space C) where
  carrier := {x | ∀ i, T.gr i ≠ j → x i=0}
  add_mem' f g i h := by simp [f i h,g i h]
  zero_mem' _ _ := rfl
  smul_mem' r _ f i h := by simp [f i h]

variable {j : Bidegree}

lemma grade_mul (M : C.End) (d : Bidegree) (e : ∀ c f, M c f ≠ 0 → gr T c = gr T f+d)
    {u : Space C} (h : u ∈ T.gradedSpace j) : toLin' M u ∈ T.gradedSpace (j+d) := by
  intro i k; change (∑ t, M i t*u t) = 0; apply Finset.sum_eq_zero; intro b _; by_cases j' : u b = 0; rw [j', mul_zero]
  by_cases h' : M i b = 0; rw [h', zero_mul]
  exact (k ((e i b h').trans (congrArg (· + d) (of_not_not (fun a => j' (h b a)))))).elim

def boundary (C : Cube G n) := toLin' C.differential

def dotOp (C : Cube G n) (k : G) := toLin' (C.dotMatrix k)

lemma boundary_sq (C : Cube G n) (x : Space C) : boundary C (boundary C x) = 0 := by
  change ((boundary C).comp (boundary C)) x = 0; unfold boundary; rw [← Matrix.toLin'_mul, C.square, _root_.map_zero, LinearMap.zero_apply]

lemma boundary_dot (k : G) (x : Space C) : boundary C (dotOp C k x) = dotOp C k (boundary C x) :=
  DFunLike.congr_fun (show ((boundary C).comp (dotOp C k)) = ((dotOp C k).comp (boundary C)) from
    by unfold boundary dotOp; rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul,C.dot_commute]) x

lemma dot_mem_grade (k : G) {x : Space C} (e : x ∈ T.gradedSpace j) :
    dotOp C k x ∈ T.gradedSpace (j+qDot) :=
  T.grade_mul (C.dotMatrix k) _ (T.degree_dot k) e

lemma boundary_mem_grade {x : Space C} (e : x ∈ T.gradedSpace j) :
    boundary C x ∈ T.gradedSpace (j+dShift) :=
  T.grade_mul _ _ T.degree_boundary e

def cycles (j : Bidegree) := LinearMap.ker (boundary C) ⊓ T.gradedSpace j

lemma boundary_mem_cycles {x : Space C} (e : x ∈ T.gradedSpace (j-dShift)) :
    boundary C x ∈ T.cycles j :=
  ⟨boundary_sq C x, sub_add_cancel j dShift ▸ boundary_mem_grade T e⟩

def boundaries (j : Bidegree) :=
  (((T.gradedSpace (j-dShift)).map (boundary C)).comap (T.cycles j).subtype)

abbrev homology (j : Bidegree) := (T.cycles j) ⧸ (T.boundaries j)

def toClass {j : Bidegree} (x : T.cycles j) := (T.boundaries j).mkQ x

@[simp] lemma mem_boundaries (x : T.cycles j) :
    x ∈ T.boundaries j ↔ ∃ y ∈ T.gradedSpace (j-dShift), boundary C y = x.val := Iff.rfl

lemma dot_mem_cycles (k : G) (x : T.cycles j) : (dotOp C k x.val) ∈ T.cycles (j+qDot) :=
  ⟨show boundary C _ =
      0 from by rw [boundary_dot, show boundary C (x : Space C) = 0 from x.2.1, _root_.map_zero], dot_mem_grade T k x.prop.2⟩

def dotHom (k : G) (j : Bidegree) : T.cycles j→ₗ[ℂ] T.cycles (j+qDot) :=
  ((dotOp C k).domRestrict _).codRestrict _ (T.dot_mem_cycles k)

def dot (k : G) (j : Bidegree) : T.homology j →ₗ[ℂ] T.homology (j+qDot) :=
  Submodule.mapQ _ _ (T.dotHom k j) (by
  intro x m; obtain ⟨y, h, a⟩ := (T.mem_boundaries x).mp m
  apply ((T.mem_boundaries _).2 ?_ : T.dotHom k j x ∈ T.boundaries _);
  refine ⟨dotOp C k y, ?_, ?_⟩
  · rw [show j+qDot-dShift = j-dShift+qDot from by abel]; exact T.dot_mem_grade k h
  rw [boundary_dot, a]; rfl)

@[simp] lemma dot_toClass (k : G) (j : Bidegree) (x : T.cycles j) :
    T.dot k j (T.toClass x) = T.toClass (T.dotHom k j x) := rfl

-- Cardinalities of active grades.
abbrev degrees := Finset.univ.image T.gr

instance (j : Bidegree) : Module.Finite ℂ (T.homology j) :=
  inferInstanceAs (Module.Finite ℂ (_ ⧸ _))

lemma zero_off_support {j} (v : j ∉ T.degrees) (x : T.homology j) : x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  have m : (x : T.cycles j) = 0 := Subtype.ext (funext (show ∀ i, (x : Space C) i = 0 from
    fun i => x.prop.2 i (fun e => v (Finset.mem_image.mpr ⟨_, mem_univ _, e⟩))))
  rw [m, _root_.map_zero]

abbrev totalHomology := ⨁ j : Bidegree, T.homology j

instance : Module.Finite ℂ T.totalHomology := by
  let E :=
    (∑ v : T.degrees, (DirectSum.lof ℂ Bidegree (T.homology) v.val).comp
        (LinearMap.proj (R := ℂ) (φ := fun x : T.degrees => T.homology x) v))
  apply Module.Finite.of_surjective E
  rw [← LinearMap.range_eq_top, eq_top_iff]; intro x _
  induction x using DirectSum.induction_on with
  | zero => exact E.range.zero_mem
  | of j x =>
    change DirectSum.lof ℂ _ _ j x ∈ E.range
    by_cases h : j ∈ T.degrees; swap; rw [T.zero_off_support h x, _root_.map_zero]; exact E.range.zero_mem
    let e := (show T.degrees from ⟨j, h⟩); refine ⟨Pi.single e x, ?_⟩
    simp only [E, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]; rw [Finset.sum_eq_single e]; simp [e]
    · intro x k s; simp [s]
    intro v; exact (v (mem_univ _)).elim
  | add x y u v => exact E.range.add_mem (u trivial) (v trivial)

end NormalizedCube

end

end OAI.Geometry.Skein.Khovanov

/-! ## Crossingless frames -/

namespace OAI.Geometry.Skein.Khovanov.NormalizedCube

open Function Equiv Equiv.Perm Matrix Finset
open scoped BigOperators Matrix DirectSum
noncomputable section

variable {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} {C : Cube G n} (T : NormalizedCube C)
  (t : n = 0) (j : Bidegree)

abbrev totalDot (k : G) : T.totalHomology →ₗ[ℂ] T.totalHomology :=
  DirectSum.toModule ℂ Bidegree _ (fun j => (DirectSum.lof ℂ Bidegree (T.homology) (j+qDot)).comp
      (T.dot k j))
include t
lemma boundary_eq_zero (C : Cube G n) : boundary C = 0 := by
  subst n; unfold boundary; simp [Cube.differential]

lemma boundaries_eq_bot : T.boundaries j=⊥ := by
  rw [eq_bot_iff]; intro x m; obtain ⟨y, v, e⟩ := (T.mem_boundaries _).1 m; rw [boundary_eq_zero t, LinearMap.zero_apply] at e; exact (Submodule.mem_bot ℂ).mpr (Subtype.ext e.symm)

def toCycles : T.homology j ≃ₗ[ℂ] T.cycles j :=
  Submodule.quotEquivOfEqBot _ (T.boundaries_eq_bot t j)

lemma localOut_toClass (x : T.cycles j) : T.toCycles t j (T.toClass x) = x :=
  Submodule.quotEquivOfEqBot_apply_mk ..

def fromHomology : T.totalHomology →ₗ[ℂ] Space C :=
  DirectSum.toModule ℂ _ _ (fun i => (T.cycles i).subtype.comp (T.toCycles t i).toLinearMap)

def basis (C : Cube G n) := Pi.basisFun ℂ C.State

@[simp] lemma fromHomology_toClass (x : T.cycles j) :
    T.fromHomology t (DirectSum.lof ℂ Bidegree (T.homology) j (T.toClass x)) = x.val := by
  rw [fromHomology, DirectSum.toModule_lof]; exact congrArg Subtype.val (T.localOut_toClass t j x)

lemma cycle_of_homogeneous (x : Space C) (p : x ∈ T.gradedSpace j) : x ∈ T.cycles j :=
  ⟨by simp [boundary_eq_zero t], p⟩

def basisCycle (x : C.State) : T.cycles (T.gr x) :=
  ⟨basis C x, T.cycle_of_homogeneous t _ _
      (fun z m => by simp [basis, Pi.single_eq_of_ne (show z ≠ x from fun h => m (congrArg _ h))])⟩

def toHomology : Space C→ₗ[ℂ] T.totalHomology :=
  (basis C).constr ℂ (fun x => DirectSum.lof ℂ Bidegree (T.homology) _
      (T.toClass (T.basisCycle t x)))

@[simp] lemma toHomology_basis (x) :
    T.toHomology t (basis C x) = DirectSum.lof ℂ Bidegree (T.homology) _
      (T.toClass (T.basisCycle t x)) :=
  (basis C).constr_basis ..

lemma toHomology_walled (x : T.cycles j) :
    T.toHomology t x.val = DirectSum.lof ℂ Bidegree (T.homology) _ (T.toClass x) := by
  let F := (DirectSum.lof ℂ Bidegree (T.homology) j).comp (T.boundaries j).mkQ
  let h (i : C.State) := (x : Space C) i • basis C i
  have m : ∀ i, h i ∈ T.cycles j := by
    intro i; by_cases e : T.gr i = j; subst j; exact (T.cycles _).smul_mem _ (T.basisCycle t i).prop
    unfold h; simp [x.prop.2 i e]
  have a i : T.toHomology t (h i) = F ⟨h i, m i⟩ := by
    by_cases e : T.gr i = j
    · subst j; unfold h; rw [_root_.map_smul, toHomology_basis]; exact (_root_.map_smul F _ (T.basisCycle t i)).symm
    have v : (x : Space C) i = 0 := x.prop.2 i e
    have b : (⟨h i, m i⟩ : T.cycles j) = 0 := Subtype.ext (by simp [h, v]); rw [b, _root_.map_zero]; simp [h, v]
  let G (i : C.State) := (⟨h i, m i⟩ : T.cycles j)
  have s : ∑ i, h i = x.val :=
    (by simpa [h, basis] using (basis C).sum_repr x.val : ∑ i, h i = x.val)
  have H : ∑ i, G i = x := Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact s)
  rw [← s, _root_.map_sum]; simp_rw [a]; change (∑ i, F (G i)) = F x; rw [← _root_.map_sum, H]

def homologyEquiv : T.totalHomology ≃ₗ[ℂ] Space C :=
  LinearEquiv.ofLinearMap (T.fromHomology t) (T.toHomology t)
  ((basis C).ext (fun i => by rw [LinearMap.comp_apply, toHomology_basis, fromHomology_toClass]; rfl))
  (DirectSum.linearMap_ext ℂ (fun j => LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    erw [LinearMap.comp_apply, LinearMap.comp_apply]
    exact ((congrArg (T.toHomology t) (T.fromHomology_toClass t j x)).trans (T.toHomology_walled t j x))))

lemma homologyEquiv_dot (k : G) (x : T.totalHomology) :
    T.homologyEquiv t (T.totalDot k x) = dotOp C k (T.homologyEquiv t x) := by
  suffices v :
      (T.fromHomology t).comp (T.totalDot k) = (dotOp C k).comp
        (T.fromHomology t) from DFunLike.congr_fun v x
  apply DirectSum.linearMap_ext; intro j; apply LinearMap.ext
  intro x; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  erw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      totalDot, DirectSum.toModule_lof]
  change T.fromHomology t (DirectSum.lof ℂ Bidegree (T.homology) _ (T.dot k j (T.toClass x))) =
    dotOp C k (T.fromHomology t (DirectSum.lof ℂ Bidegree (T.homology) _ (T.toClass x)))
  rw [T.dot_toClass, fromHomology_toClass, fromHomology_toClass]; rfl

lemma no_shifts (p : T.framingShift = 0) (x : C.State) :
    T.gr x = (0, OrbitLabels.degree _ x.snd) := by
  subst n; have i := T.crossingCount_eq; rw [gr, show T.negative=0 by omega,show T.positive=0 by omega,p,
    show x.fst.card = 0 from Finset.card_eq_zero.mpr (Subsingleton.elim _ _)]; simp

end

end OAI.Geometry.Skein.Khovanov.NormalizedCube

/-! Test for reparametrization compatibility of a functorial signed ordinary realization
carrying this W-normalized mirror grading. -/

namespace OAI.Geometry.Skein.Khovanov

open Function Equiv Equiv.Perm Finset
noncomputable section

variable {G H I : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] [Fintype I]
  [DecidableEq I]
variable {p q : Perm G} {u v : G}

lemma OrbitMerge.card_orbits (w : OrbitMerge p q u v) :
    Fintype.card (Orbit p) = Fintype.card (Orbit q) +1 := by
  have h := Fintype.card_congr w.inputEquiv
  have k := Fintype.card_congr w.outputEquiv
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_unit] at *; omega

lemma OrbitSurgery.card_orbits_adjacent (w : OrbitSurgery p q u v) :
    Fintype.card (Orbit p) = Fintype.card (Orbit q) +1 ∨ Fintype.card (Orbit q) =
      Fintype.card (Orbit p)+1 := by
  by_cases h : orbit q u = orbit q v
  · exact Or.inl (OrbitMerge.card_orbits ⟨w, h⟩)
  exact Or.inr (OrbitMerge.card_orbits ⟨w.symm, w.sameOrbit_iff_not.mpr h⟩)

end

end OAI.Geometry.Skein.Khovanov
