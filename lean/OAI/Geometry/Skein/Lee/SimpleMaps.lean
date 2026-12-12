import OAI.Geometry.Skein.Lee.Cancellation
import OAI.Geometry.Skein.Lee.MatchedDifferential

/-!
Diagonal endomorphisms of quantum degree zero are scalar under a connectivity hypothesis. Loop
projections and triangular extensions give criteria for uniqueness up to homotopy.
-/

namespace OAI.Geometry.Skein.Lee.Complexes

open Function Classical Matching GradedSum ChainComplex GradedEquiv
open scoped Matrix BigOperators
noncomputable section
variable {A B : Type}[Fintype A][Finite B]
namespace ChainComplex

abbrev shifted (x : Matching A B) (h q : ℤ) : ChainComplex A B := zeroDifferential (singleton x h q)

def Concentrated (M : ChainComplex A B) (h : ℤ) : Prop := ∀ x, M.gradedSum.h x = h

namespace Concentrated
variable {h q : ℤ} {M N : ChainComplex A B} (i : M.Concentrated h)
include i
lemma eq_zero {a b : ℤ} {f : Matrices M N} (u : N.Concentrated q) (p : q ≠ a+h)
    (e : f ∈ M.filteredMaps N a b) :
    f = 0 := by
  apply by_row; intro x y; apply (GradedSum.mem_filteredMaps_iff.mp e).homological; rw [i y, u x]; exact p

lemma d_eq_zero : M.d = 0 := eq_zero i i (by omega) M.d_filtered

lemma mem_hom {a b f} (u : N.Concentrated q) (e : f ∈ ChainComplex.filteredMaps M N a b) :
    f ∈ Hom M N a b :=
  (mem_hom_iff ..).mpr ⟨e, by simp [ChainComplex.homDifferential_apply, i.d_eq_zero, u.d_eq_zero]⟩

lemma homotopic_iff {f g a b} (u : N.Concentrated q) : M.Homotopic N a b f g ↔ f = g := by
  constructor
  · rintro ⟨x, y, e⟩; rw [ChainComplex.homDifferential_apply, i.d_eq_zero, u.d_eq_zero] at e; apply sub_eq_zero.mp; simpa using e
  rintro rfl; apply Homotopic.refl
omit i
lemma shifted (x : Matching A B) (h q : ℤ) :
    (ChainComplex.shifted x h q).Concentrated h := fun _ => rfl

end Concentrated

/-- Literal single shape (with harmless change of registration and indexed summands). -/
structure SingleTerm (M : ChainComplex A B) (x : Matching A B) (h q : ℤ) where
  equivalence : GradedEquiv (unshifted x).gradedSum M.gradedSum h q
  scale_eq_one (a : (unshifted x).gradedSum.Vertex) : equivalence.scale a = 1

namespace SingleTerm
variable {x y : Matching A B} {M N : ChainComplex A B} {a b h q : ℤ} (w : SingleTerm M x a b)
  (v : SingleTerm N y h q)

def shiftedTerm (s : Matching A B) (h q : ℤ) : SingleTerm (shifted s h q) s h q := {
 equivalence := { vertexEquiv := Equiv.refl Unit, localEquiv _ := ColoringEquiv.refl _, degree _ := (zero_add h).symm, quantumDegree _ := (zero_add q).symm }
 scale_eq_one _ := rfl }
include w
lemma concentrated : M.Concentrated a := by
  intro i; obtain ⟨i, rfl⟩ := w.equivalence.vertexEquiv.surjective i; simpa only [unshifted, zeroDifferential, GradedSum.singleton, zero_add] using w.equivalence.degree i

lemma quantumDegree (i) : M.gradedSum.q i = b := by
  obtain ⟨i, rfl⟩ := w.equivalence.vertexEquiv.surjective i; simpa only [unshifted, zeroDifferential, GradedSum.singleton, zero_add] using w.equivalence.quantumDegree i

abbrev vertex := w.equivalence.vertexEquiv (show (unshifted x).gradedSum.Vertex from ())

abbrev coloringEquiv : ColoringEquiv x (M.gradedSum.resolution w.vertex) :=
  w.equivalence.localEquiv ()

lemma vertex_eq (i : M.gradedSum.Vertex) : i = w.vertex := by
  obtain ⟨j, rfl⟩ := w.equivalence.vertexEquiv.surjective i; rfl

def homotopyEquiv : HomotopyEquiv (unshifted x) M a b :=
  w.equivalence.homotopyEquiv ((Concentrated.shifted x 0 0).mem_hom w.concentrated
      w.equivalence.forward_filtered)

def along (e : x.ColoringEquiv y) : SingleTerm M y a b where
 equivalence := { vertexEquiv := w.equivalence.vertexEquiv, localEquiv i := (e.symm).trans (w.equivalence.localEquiv i), degree i := w.equivalence.degree i, quantumDegree i := w.equivalence.quantumDegree i }
 scale_eq_one _ := rfl

abbrev stateEquiv : x.State ≃ M.gradedSum.State :=
  (ChainComplex.stateEquiv x).trans w.equivalence.stateEquiv

lemma stateEquiv_apply (u) :
    w.stateEquiv u = (⟨w.vertex, w.coloringEquiv.val u⟩ : M.gradedSum.State) := rfl

variable {C D E F : Type} [Fintype C][Finite D][Fintype E][Finite F]

omit w
def tensor (Z : TensorOperation A B C D E F) (x : Matching A B) (y : Matching C D) (a b h q : ℤ) :
    SingleTerm (Z.tensorComplex (shifted x a b) (shifted y h q)) (Z.obj x y) (a+h) (b+q) where
 equivalence := {
   vertexEquiv := ⟨fun _ => ((), ()), fun _ => (), fun _ => rfl, fun _ => rfl⟩
   localEquiv i := ColoringEquiv.refl _
   degree _:= by change _=0+(a+h); rw [zero_add];rfl
   quantumDegree _:= by change _=0+(b+q); rw [zero_add];rfl }
 scale_eq_one _ := rfl

end SingleTerm
end ChainComplex
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes.ChainComplex.SingleTerm

open Function Classical Matching GradedSum ChainComplex GradedEquiv
open scoped BigOperators Matrix
noncomputable section
variable {A B : Type}[Fintype A][Finite B]
variable {M N K : ChainComplex A B} {x y z : Matching A B} {a b c d e r h q m : ℤ}
  (w : SingleTerm M x a b) (p : SingleTerm N y c d) (g : SingleTerm K z e r)

abbrev restrictMatrix (f : Matrices M N) : x.StateMatrix y :=
  Matrix.of fun j i => f (p.stateEquiv j) (w.stateEquiv i)

lemma restrict_mul (f : Matrices M N) (s : Matrices N K) :
    w.restrictMatrix g (s*f) = p.restrictMatrix g s * w.restrictMatrix p f := by
  ext i j; simp only [restrictMatrix, Matrix.of_apply, Matrix.mul_apply]; exact Eq.symm (p.stateEquiv.sum_comp (fun k => s (g.stateEquiv i) k*f k (w.stateEquiv j)))

lemma injective_restrict : Injective (w.restrictMatrix p) := by
  intro f j v; ext a b; obtain ⟨i, rfl⟩ := p.stateEquiv.surjective a; obtain ⟨x, rfl⟩ := w.stateEquiv.surjective b; exact congrFun (congrFun v i) x

@[simp] lemma restrict_one [DecidableEq M.gradedSum.State][DecidableEq x.State] :
    w.restrictMatrix w 1 = 1 := by
  ext i y; simp [restrictMatrix, Matrix.one_apply]

@[simp] lemma restrict_zero : w.restrictMatrix p 0 = 0 := rfl

@[simp] lemma post_add (f g : Matrices M N) :
    w.restrictMatrix p (f+g) = w.restrictMatrix p f+w.restrictMatrix p g := rfl

@[simp] lemma restrict_smul (t : ℂ) (f : Matrices M N) :
    w.restrictMatrix p (t•f) = t•w.restrictMatrix p f := rfl

lemma mem_hom_iff (u : c = h+a) (l : m = q+b-d) (f : Matrices M N) :
    f ∈ M.Hom N h q ↔ w.restrictMatrix p f ∈ x.filteredMaps y m := by
  subst m
  constructor
  · intro t
    have k :=
      (GradedSum.mem_filteredMaps_iff.mp (((ChainComplex.mem_hom_iff ..).mp t).1)).filtered p.vertex
        w.vertex
    rw [w.quantumDegree, p.quantumDegree] at k; exact w.coloringEquiv.pullback_filtered p.coloringEquiv k
  intro t
  apply w.concentrated.mem_hom p.concentrated; apply GradedSum.mem_filteredMaps_iff.mpr; constructor
  · intro i j k; exact False.elim (k (by rw [p.concentrated i, w.concentrated j, u]))
  intro i j; rw [p.vertex_eq i, w.vertex_eq j, w.quantumDegree, p.quantumDegree]; convert w.coloringEquiv.symm.pullback_filtered p.coloringEquiv.symm t using 1
  ext a b
  let v : y.State ≃ (N.gradedSum.resolution p.vertex).State := p.coloringEquiv.val; let z : x.State ≃ (M.gradedSum.resolution w.vertex).State := w.coloringEquiv.val
  change _ = f (p.stateEquiv (v.symm a)) (w.stateEquiv (z.symm b)); rw [w.stateEquiv_apply, p.stateEquiv_apply]; change _ = f ⟨_, v (v.symm a)⟩ ⟨_, z (z.symm b)⟩; rw [v.apply_symm_apply, z.apply_symm_apply]; rfl

def extendMatrix (f : StateMatrix x y) : Matrices M N :=
  Matrix.of fun j i => f (p.stateEquiv.symm j) (w.stateEquiv.symm i)

@[simp] lemma restrict_extend (f) : w.restrictMatrix p (w.extendMatrix p f) = f := by
  ext i y;simp [extendMatrix, restrictMatrix]

lemma proportional_minimalMap (u : c = h+a) (l : m = q+b-d) (t : CircleCoordinates x y m)
    {f : Matrices M N} (i : f ∈ M.Hom N h q) :
    ∃ c : ℂ, f = c• w.extendMatrix p (minimalMap t.coordinates) := by
  have F := (w.mem_hom_iff p u l _).mp i; rw [t.degree_eq] at F
  obtain ⟨b, k⟩ := Matching.proportional_minimalMap t.coordinates F; exact ⟨b, w.injective_restrict p (by rw [w.restrict_smul, w.restrict_extend, k])⟩

def scaledEquiv (k : x.ColoringEquiv y) (u : c = h+a) (f : d = q+b) : HomotopyEquiv M N h q := by
  have v := (w.homotopyEquiv.symm.trans (singletonHomotopyEquiv k)).trans p.homotopyEquiv
  exact cast (congrArg₂ (fun a b => HomotopyEquiv M N a b) (show -a+0+c = h by omega)
      (show -b+0+d = q by omega)) v

include w p in
lemma exists_inverse (u : c = h+a) (f : d = q+b) (k : x.ColoringEquiv y)
    (r : CircleCoordinates x y 0) {s : Matrices M N} (i : s ∈ Hom M N h q) (t : s ≠ 0) :
   ∃ l ∈ Hom N M (-h) (-q), s*l = 1 ∧ l*s = 1 := by
  let o := w.scaledEquiv p k u f
  obtain ⟨b', x'⟩ := w.proportional_minimalMap p u (by omega) r i
  obtain ⟨a', j⟩ := w.proportional_minimalMap p u (by omega) r o.forward_mem
  have h₀ : o.forward ≠ 0 := by
    intro v; have z := (w.concentrated.homotopic_iff w.concentrated).mp o.left_inv; rw [v, Matrix.mul_zero] at z
    let c := w.stateEquiv ((r.coordinates.equiv Bool (undotted r.Circles)).source)
    have a := congrFun (congrFun z c) c; simp at a
  have b : b' ≠ 0 := fun t' => t (x'.trans (by rw [t', zero_smul])); have a : a' ≠ 0 := fun t => h₀ (j.trans (by rw [t, zero_smul]))
  have J : (o.rescale (b'/a') (div_ne_zero b a)).forward=s := by change (b'/a') • o.forward= s; rw [j,x',smul_smul,div_mul_cancel₀ _ a]
  set g := o.rescale (b'/a') (div_ne_zero b a); change g.forward = s at J
  exact ⟨_, g.inverse_mem, J ▸ (p.concentrated.homotopic_iff p.concentrated).mp g.right_inv,
      J ▸ (w.concentrated.homotopic_iff w.concentrated).mp g.left_inv ⟩

lemma restrict_entry_ne_zero (u : c = h+a) (l : m = q+b-d) (t : CircleCoordinates x y m)
    {f : Matrices M N} (i : f ∈ Hom M N h q) (Q : f ≠ 0) (u' : x.State) (v : y.State)
    (p' : SameEnds u' v) :
    f (p.stateEquiv v) (w.stateEquiv u') ≠ 0 :=
  t.entry_ne_zero ((w.mem_hom_iff p u l f).mp i) (fun i => Q (w.injective_restrict p
        (i.trans (w.restrict_zero p).symm))) u' v p'

lemma extendMatrix_apply (f : StateMatrix x y) (u v) :
    w.extendMatrix p f (p.stateEquiv u) (w.stateEquiv v) = f u v :=
  congrFun (congrFun (w.restrict_extend p f) u) v

end

end OAI.Geometry.Skein.Lee.Complexes.ChainComplex.SingleTerm

namespace OAI.Geometry.Skein.Lee.Complexes

noncomputable section

open Contraction
open scoped Matrix Classical

namespace GradedSum

variable {A B : Type} [Fintype A]
variable {M N : GradedSum A B}

-- Endpoint alignment/basic degree test at source i,target j.
structure Allows (h : ℤ) (i : M.State) (j : N.State) : Prop where
  height : N.h j.1 = h + M.h i.1
  ends : Matching.SameEnds i.2 j.2

def Preserves (h : ℤ) (f : M.Maps N) : Prop :=
  ∀ ⦃i j⦄, f j i ≠ 0 → Allows h i j

variable {h q : ℤ} {f : M.Maps N}

lemma preserves (l : f ∈ M.filteredMaps N h q) : Preserves h f := by
  intro i j H
  replace l := mem_filteredMaps_iff.mp l
  have x : row f j.fst i.fst j.snd i.snd ≠ 0 := H
  constructor
  · by_contra t
    have y := l.1 j.fst i.fst t
    rw [y] at x; exact x rfl
  by_contra z; exact x (Matching.entry_zero_of_incompatible (l.2 j.fst i.fst) z)

end GradedSum

namespace ChainComplex

variable {A B : Type} [Fintype A] [Finite B]

abbrev States (M : ChainComplex A B) := M.gradedSum.State

abbrev HasMatching (M : ChainComplex A B) := Matched M.d

variable {M N T : ChainComplex A B}

lemma hom_support {h q : ℤ} {f : M.Matrices N} (a : f ∈ M.Hom N h q) :
    GradedSum.Preserves h f := GradedSum.preserves ((mem_hom_iff ..).mp a).1

lemma hom0_comm {q : ℤ} {f : M.Matrices N} (a : f ∈ M.Hom N 0 q) :
    N.d * f = f * M.d := by simpa [homDifferential_apply, sub_eq_zero] using ((mem_hom_iff ..).mp a).2

lemma Homotopic.eq_on_isolated {h q : ℤ} {f g : M.Matrices N} (k : Homotopic M N h q f g)
    {s t} (a : Isolated M.d s) (b : Isolated N.d t) : f t s = g t s := by
  obtain ⟨z, _, u⟩ := k
  rw [homDifferential_apply] at u
  apply sub_eq_zero.mp
  rw [← Matrix.sub_apply, u, Matrix.sub_apply, Matrix.smul_apply, a.outgoing, b.incoming]
  simp

lemma HasMatching.complete (k : M.HasMatching) : HasContraction M.d :=
  Matched.hasContraction k M.d_sq_zero

/-- If s is isolated (oriented state in applications), N full, and t the only possibly
accessible isolated state of the target, *every* equivalence induces a nonzero coefficient
on that channel. -/
structure LocalPivot (M N : ChainComplex A B) (s : M.States) (t : N.States) : Prop where
  source_isolated : Isolated M.d s
  target_isolated : Isolated N.d t
  matched : N.HasMatching
  unique_target : ∀ u, Isolated N.d u → GradedSum.Allows 0 s u → u = t

lemma LocalPivot.entry_ne_zero {q : ℤ} (z : M.HomotopyEquiv N 0 q) {s t} (p : LocalPivot M N s t) :
    z.forward t s ≠ 0 := by
  have r : z.inverse ∈ Hom N M 0 (-q) := by simpa using z.inverse_mem
  have H := z.left_inv.eq_on_isolated p.source_isolated p.source_isolated
  rw [Matrix.one_apply_eq, compose_on_isolated p.matched.complete (hom0_comm r)
    (hom0_comm z.forward_mem) p.source_isolated p.source_isolated] at H
  intro h
  suffices g : (0:ℂ) = 1 by norm_num at g
  rw [← H]
  symm
  refine Finset.sum_eq_zero fun i t => ?_
  by_cases f : z.forward i s = 0
  · simp [f]
  rw [p.unique_target i (Finset.mem_filter.mp t).2 (hom_support z.forward_mem f), h, mul_zero]

end ChainComplex

end

end OAI.Geometry.Skein.Lee.Complexes

/-!
## Diagonal lemma

In the equivariant filtered category over ℂ, any diagonal endomorphism of a `Matching` with
q-degree 0 is a scalar.
-/

namespace OAI.Geometry.Skein.Lee.Complexes

noncomputable section

open scoped Matrix Classical
open Contraction

namespace Matching
variable {A B : Type} [Fintype A] [Finite B]

lemma diagonal_scalar {X : Matching A B} {f : X.StateMatrix X} (h : f ∈ filteredMaps X X 0)
    (diag : ∀ i j, i ≠ j → f i j = 0) : ∃ c : ℂ, ∀ i, f i i = c := by
  let P := orbitCoordinates X X
  obtain ⟨c, e⟩ := proportional_minimalMap P (by
    simpa using VerticalComposition.filtered (minimalMap_filtered P) h :
      f * minimalMap P ∈ filteredMaps X X _)
  refine ⟨c, ?_⟩
  intro i
  have Y := congrFun (congrFun e i) i
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_eq_single i] at Y
  · exact mul_right_cancel₀ (minimalMap_entry_ne_zero P ⟨i, i, rfl, rfl⟩) Y
  · exact fun j _ g => by rw [diag i j g.symm, zero_mul]
  simp

end Matching
namespace ChainComplex
variable {A B : Type} [Fintype A] [Finite B]

open Relation

/-- Underlying directed support of the differential at resolution level. -/
def Adjacent (M : ChainComplex A B) (x y : M.gradedSum.Vertex) := GradedSum.row M.d y x ≠ 0

def ConnectedCube (M : ChainComplex A B) := ∀ i j, EqvGen (Adjacent M) i j

variable {M : ChainComplex A B} {f : M.Matrices M}

private lemma intertwinesDiag {I : Type*} (d : Matrix I I ℂ) [Fintype I] (f : Matrix I I ℂ)
    (each : ∀ i j, i ≠ j → f i j = 0) (h : d * f = f * d)
    (i j : I) (nz : d i j ≠ 0) : f i i = f j j := by
  apply mul_right_cancel₀ nz
  rw [mul_comm (f j j)]
  exact ((calc
    _ = (f*d) i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · exact fun b _ v => by rw [each i b v.symm, zero_mul]
      simp
    _ = (d*f) i j := by rw [h]
    _ = _ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · exact fun b _ v => by rw [each b j v, mul_zero]
      simp))

lemma diagonal_unique [DecidableEq M.States] (h : M.ConnectedCube)
    (each : ∀ i j, i ≠ j → f i j = 0) (l : f ∈ Hom M M 0 0)
    {i} (n : f i i = 1) : f = 1 := by
  have D : ∀ x, ∃ c : ℂ, ∀ t, f ⟨x, t⟩ ⟨x, t⟩ = c := by
    intro x
    apply @Matching.diagonal_scalar _ _ _ _ _ (GradedSum.row f x x)
    · simpa using (GradedSum.mem_filteredMaps_iff.mp ((mem_hom_iff ..).mp l).1).2 x x
    exact fun i j t => each _ _ (by simpa using t)
  choose c p using D
  have a (x y) (h : Adjacent M x y) : c x = c y := by
    obtain ⟨b, e, v⟩ : ∃ b e, GradedSum.row M.d y x b e ≠ 0 := by
      by_contra! t
      exact h (Matrix.ext fun b e => t b e)
    rw [← p x e, ← p y b]
    exact (intertwinesDiag M.d f each (hom0_comm l) _ _ v).symm
  have b (x y) (r : EqvGen M.Adjacent x y) : c x = c y := by
    induction r with
    | rel _ _ v => exact a _ _ v
    | refl => rfl
    | symm _ _ _ b => exact b.symm
    | trans _ _ _ _ _ b t => exact b.trans t
  ext j k
  by_cases v : j = k
  · subst j
    exact (p k.1 k.2).trans ((b _ i.1 (h ..)).trans
      ((p i.1 i.2).symm.trans (n.trans (Matrix.one_apply_eq k).symm)))
  exact (each _ _ v).trans (Matrix.one_apply_ne v).symm

structure DetectsDegree {P : Type} [PartialOrder P] (m : Filtration P M.d) : Prop where
  degree_eq {x y} : m.grade x = m.grade y → M.gradedSum.h x.1 = M.gradedSum.h y.1
  degree_ne {x y} : m.grade x < m.grade y → M.gradedSum.h x.1 ≠ M.gradedSum.h y.1

variable {P : Type} [PartialOrder P] {m : Filtration P M.d}

lemma DetectsDegree.graded_isolated (a : DetectsDegree m) : ∀ i, m.gradedIsolated i := by
  suffices t : m.gradedDifferential = 0 from fun i => show Isolated m.gradedDifferential i by rw [t]; exact Contraction.zero _
  ext j i
  simp only [Filtration.gradedDifferential, gradedPart, Matrix.of_apply]
  split
  · rename_i eq
    by_contra! n
    have u := (GradedSum.preserves M.d_filtered n).height
    have v := a.degree_eq eq
    omega
  rfl

lemma sweep_identity [DecidableEq M.States] (l : f ∈ Hom M M 0 0) (h : M.ConnectedCube)
    {p : SupportPattern M.States M.States} (a : DetectsDegree m)
    (u : ∀ i j, m.grade i = m.grade j → p.possible i j → i = j)
    (e : p.Valid m m f) {i} (c : f i i = 1) : f = 1 := by
  refine diagonal_unique h (fun s t d => ?_) l c
  by_contra! x
  have eq : m.grade t = m.grade s := (e.respectsOrder x).eq_or_lt.resolve_right (by
    have y : M.gradedSum.h t.fst = M.gradedSum.h s.fst :=
      (zero_add _).symm.trans (hom_support l x).height.symm
    exact fun r => a.degree_ne r y)
  exact d (u t s eq (e.support (a.graded_isolated t) (a.graded_isolated s) eq x)).symm

end ChainComplex

end

end OAI.Geometry.Skein.Lee.Complexes

/-! A homogeneous position in which there is at most one independent map, up to homotopy. -/

namespace OAI.Geometry.Skein.Lee.Complexes.ChainComplex

noncomputable section

open scoped Matrix Classical

variable {A B : Type} [Fintype A][Finite B]

variable {M N K : ChainComplex A B} {h q a b : ℤ}

lemma HomotopyEquiv.cancel_postcomp {x y : Matrices M N} (v : HomotopyEquiv N K a b)
    (f : x ∈ M.Hom N h q) (g : y ∈ M.Hom N h q)
    (e : M.Homotopic K (a+h) (b+q) (v.forward*x) (v.forward*y)) : M.Homotopic N h q x y :=
  (homotopic_comp_iff _ _ v.left_inv v.forward_mem v.inverse_mem f g).mp e

lemma HomotopyEquiv.cancel_precomp {x y : Matrices M N} (v : HomotopyEquiv K M a b)
    (f : x ∈ M.Hom N h q) (g : y ∈ M.Hom N h q)
    (e : K.Homotopic N (h+a) (q+b) (x*v.forward) (y*v.forward)) : M.Homotopic N h q x y := by
  have t := e.precomp v.inverse_mem
  simp only [add_neg_cancel_right, Matrix.mul_assoc] at t
  exact ((v.symm.mul_inverse_forward x f).symm.trans t).trans (v.symm.mul_inverse_forward y g)

def NonNullHomotopic (M N : ChainComplex A B) (h q : ℤ) (f : Matrices M N) :=
  ¬ M.Homotopic N h q f 0

def UniqueUpToScalar (M N : ChainComplex A B) (h q : ℤ) :=
  ∀ ⦃f g⦄, f ∈ M.Hom N h q → g ∈ M.Hom N h q →
    M.NonNullHomotopic N h q f →
    ∃ c : ℂ, M.Homotopic N h q (c • f) g

open Contraction

namespace NonNullHomotopic

lemma pivot {s t} {f : Matrices M N} (r : f t s ≠ 0) (a : Isolated M.d s) (b : Isolated N.d t) :
    NonNullHomotopic M N h q f := fun v => r (v.eq_on_isolated a b)

lemma post {f} (i : NonNullHomotopic M N h q f) (g : HomotopyEquiv N K a b)
    (u : f ∈ M.Hom N h q) : NonNullHomotopic M K (a+h) (b+q) (g.forward*f) := by
  intro v
  apply i; exact g.cancel_postcomp u (Submodule.zero_mem _) (by rwa [Matrix.mul_zero])

lemma pre {f} (i : NonNullHomotopic M N h q f) (g : HomotopyEquiv K M a b)
    (u : f ∈ M.Hom N h q) : NonNullHomotopic K N (h+a) (q+b) (f*g.forward) := by
  intro v
  apply i; exact g.cancel_precomp u (Submodule.zero_mem _) (by rwa [Matrix.zero_mul])

end NonNullHomotopic

namespace UniqueUpToScalar

lemma post (e : HomotopyEquiv N K a b) (z : UniqueUpToScalar M K (a+h) (b+q)) :
    UniqueUpToScalar M N h q := by
  intro f g u v i
  obtain ⟨c, k⟩ := z (mul_mem_hom e.forward_mem u) (mul_mem_hom e.forward_mem v) (i.post e u)
  exact ⟨c, e.cancel_postcomp (Submodule.smul_mem _ _ u) v (by rwa [Matrix.mul_smul])⟩

lemma pre (e : HomotopyEquiv K M a b) (z : UniqueUpToScalar K N (h+a) (q+b)) :
    UniqueUpToScalar M N h q := by
  intro f g u v i
  obtain ⟨c, k⟩ := z (mul_mem_hom u e.forward_mem) (mul_mem_hom v e.forward_mem) (i.pre e u)
  exact ⟨c, e.cancel_precomp (Submodule.smul_mem _ _ u) v (by rwa [Matrix.smul_mul])⟩

lemma normalized (z : UniqueUpToScalar M N h q)
    {f g} (w : f ∈ M.Hom N h q) (p : g ∈ M.Hom N h q)
    {s t} (l : Isolated M.d s) (k : Isolated N.d t)
    (i : f t s = 1) (u : g t s = 1) : M.Homotopic N h q f g := by
  obtain ⟨c, y⟩ := z w p (NonNullHomotopic.pivot (by rw [i]; exact one_ne_zero) l k)
  have d := y.eq_on_isolated l k
  rw [Matrix.smul_apply, i, smul_eq_mul, mul_one, u] at d
  rwa [d, one_smul] at y

lemma faithful {C D : Type} [Fintype C] [Finite D]
    (U : ComplexFunctor A B C D)
    (e : ∀ ⦃f g⦄, f ∈ M.Hom N h q → g ∈ M.Hom N h q →
      Homotopic (U.obj M) (U.obj N) h q (U.map M N h f) (U.map M N h g) → Homotopic M N h q f g)
    (z : UniqueUpToScalar (U.obj M) (U.obj N) h q) : UniqueUpToScalar M N h q := by
  intro f g u v i
  obtain ⟨c, p⟩ :=
    z (U.map_mem_hom u) (U.map_mem_hom v) (fun x => i (e u (Submodule.zero_mem _)
          (by rwa [map_zero])))
  exact ⟨_, e (Submodule.smul_mem _ c u) v (by rwa [map_smul])⟩

open Matching

lemma singleTerm {x y : Matching A B} {r t : ℤ} (w : SingleTerm M x a b)
    (p : SingleTerm N y r t) (l : r = h+a) (k : CircleCoordinates x y (q+b-t)) :
    UniqueUpToScalar M N h q := by
  intro f g u v e
  obtain ⟨c, rfl⟩ := w.proportional_minimalMap p l rfl k u
  obtain ⟨d, rfl⟩ := w.proportional_minimalMap p l rfl k v
  have z : c ≠ 0 := by
    rintro rfl
    apply e; rw [zero_smul]
    exact Homotopic.refl _
  refine ⟨d/c, ?_⟩
  rw [smul_smul, div_mul_cancel₀ _ z]
  exact Homotopic.refl _

end UniqueUpToScalar

end

end OAI.Geometry.Skein.Lee.Complexes.ChainComplex

namespace OAI.Geometry.Skein.Lee.Complexes.ChainComplex

open Function Fintype GradedSum Classical
open scoped BigOperators Matrix
noncomputable section
variable {A B : Type} [Fintype A] [Finite B] {M N T U P Q : ChainComplex A B}
  {f : M.Matrices N} {g : P.Matrices Q} {h q : ℤ}
namespace Extension
variable (w : Extension T f) (p : Extension U g)
attribute [local simp] GradedSum.Biproduct.pj GradedSum.Biproduct.qi GradedSum.Biproduct.qj
  GradedSum.Biproduct.pi

private lemma takes_back' (l : M.Matrices M) (r : N.Matrices N) (c : M.Matrices N)
    (h : Homotopic M M 0 0 l 1) (q : Homotopic N N 0 0 r 1)
    (m : w.toBiproduct.upper w.toBiproduct l r c ∈ Hom T T 0 0) :
    let y := w.toBiproduct.upper w.toBiproduct l r c
    ∃ x ∈ Hom T T 0 0, Homotopic T T 0 0 (x*y) 1 ∧ Homotopic T T 0 0 (y*x) 1 := by
  intro y
  obtain ⟨l', i, k⟩ := h; obtain ⟨r', j, v⟩ := q
  let V := f*l'-χ (0-1) •(r'*f)
  let b := w.toBiproduct.upper w.toBiproduct 0 0 (c-V)
  have H : Homotopic T T 0 0 y (1+b) := by
    refine ⟨w.toBiproduct.upper w.toBiproduct l' r' 0, w.toBiproduct.upper_filtered w.toBiproduct i
        j (by simp), ?_⟩
    dsimp only [y, b]; rw [differential_upper, ← k, ← v, map_zero, zero_add, ← w.toBiproduct.upper_identity, ← GradedSum.Biproduct.up_add, ← GradedSum.Biproduct.up_sub]
    congr 1 <;> first | rfl | (try simp [V])
  have e := H.mem_hom m; have x : b ∈ Hom T T 0 0 := (show (1+b)-1 = b by abel) ▸ Submodule.sub_mem _ e one_mem_hom
  have g : (1-b) ∈ Hom T T 0 0 := Submodule.sub_mem _ one_mem_hom x
  have w : b*b=0 := by dsimp only [b]; rw [GradedSum.Biproduct.up_mul]; simp; exact GradedSum.Biproduct.up_zero ..
  exact ⟨1-b,
      g, by simpa [sub_mul, mul_add, w] using H.postcomp g, by simpa [mul_sub, add_mul, w] using H.precomp g⟩

include w p in
lemma exists_extension_equiv (α : HomotopyEquiv M P h q) (β : HomotopyEquiv N Q h q)
    (m : Homotopic M Q (h+1) q (χ h •(β.forward*f)) (g*α.forward)) :
    ∃ c, ∃ w' : HomotopyEquiv T U h q, w'.forward = w.toBiproduct.upper p.toBiproduct α.forward
      β.forward c := by
  have V : Homotopic P N (-h+1) (-q) (χ (-h) •(β.inverse*g)) (f*α.inverse) := by

    have x := ((m.precomp α.inverse_mem).postcomp β.inverse_mem)
    have γ :
        Homotopic P N (-h+1) (-q) ((χ h) •((β.inverse*β.forward)*(f*α.inverse)))
          ((β.inverse*g)*(α.forward*α.inverse)) := by
      convert x using 1; all_goals simp [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
    have g₀ := γ.smul (χ h)
    have u := (Homotopic.precomp β.left_inv (mul_mem_hom w.map_mem α.inverse_mem))
    have v := (Homotopic.postcomp α.right_inv (mul_mem_hom β.inverse_mem p.map_mem)).smul (χ h)
    simp only [smul_smul, χ_flat, one_smul, Matrix.one_mul] at g₀ u; simp only [χ_neg, Matrix.mul_one] at v ⊢
    simp only [zero_add, add_comm 1 (-h), add_zero] at u v; exact (v.symm.trans g₀.symm).trans u
  obtain ⟨u, a⟩ := w.exists_upper_block p α.forward β.forward α.forward_mem β.forward_mem m
  obtain ⟨v, b⟩ := p.exists_upper_block w α.inverse β.inverse α.inverse_mem β.inverse_mem V
  let x := w.toBiproduct.upper p.toBiproduct α.forward β.forward u
  let y := p.toBiproduct.upper w.toBiproduct α.inverse β.inverse v
  have l : ∃ r ∈ Hom T T 0 0, Homotopic T T 0 0 (r*(y*x)) 1 := by
    have t:y*x∈Hom T T 0 0:=by simpa only [neg_add_cancel] using mul_mem_hom b a
    dsimp only [x, y] at t ⊢; rw [GradedSum.Biproduct.up_mul] at t ⊢
    obtain ⟨r, i, j, _⟩ := takes_back' w _ _ _ α.left_inv β.left_inv t;exact ⟨r, i, j⟩
  have k : ∃ r ∈ Hom U U 0 0, Homotopic U U 0 0 ((x*y)*r) 1 := by
    have t:x*y∈Hom U U 0 0:=by simpa only [add_neg_cancel] using mul_mem_hom a b
    dsimp only [x, y] at t ⊢; rw [GradedSum.Biproduct.up_mul] at t ⊢
    obtain ⟨r, i, _, j⟩ := takes_back' p _ _ _ α.right_inv β.right_inv t; exact ⟨r, i, j⟩
  obtain ⟨r, i, l⟩ := l; obtain ⟨s, j, k⟩ := k
  set d := r*y; set f:= y*s; have D : d∈ Hom U T (-h) (-q) := by simpa only [zero_add] using mul_mem_hom i b
  have F : f∈Hom U T (-h) (-q):=by simpa only [add_zero] using mul_mem_hom b j
  rw [← Matrix.mul_assoc] at l; rw [Matrix.mul_assoc] at k; change Homotopic U U 0 0 (x*f) 1 at k; change Homotopic T T 0 0 (d*x) 1 at l
  have τ := l.precomp F; have σ := k.postcomp D; simp only [zero_add, add_zero, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one] at τ σ
  have i := (σ.symm.trans τ).postcomp a; simp only [add_neg_cancel] at i
  exact ⟨u, ⟨x, d, a, D, l, i.trans k⟩, rfl⟩

/-- Matrix upper triangular with respect to the chosen decomposition. -/
def Upper (v : Matrices T U) : Prop :=
  p.p * v * w.j = 0

lemma exists_upper_equiv
    (u : M.NonNullHomotopic N 1 0 f) (v : P.NonNullHomotopic Q 1 0 g)
    (s : M.UniqueUpToScalar N 1 0)
    (m : HomotopyEquiv M P 0 0) (n : HomotopyEquiv N Q 0 0) :
    ∃ z : HomotopyEquiv T U 0 0, Upper w p z.forward := by
  have l : M.UniqueUpToScalar Q 1 0 := UniqueUpToScalar.post n.symm (by simpa using s)
  have i : n.forward*f ∈ M.Hom Q 1 0 := by simpa using mul_mem_hom n.forward_mem w.map_mem
  have j : g*m.forward ∈ M.Hom Q 1 0 := by simpa using mul_mem_hom p.map_mem m.forward_mem
  have k : NonNullHomotopic M Q 1 0 (n.forward*f) := by simpa only [zero_add] using u.post n w.map_mem
  have r : NonNullHomotopic M Q 1 0 (g*m.forward) := by simpa only [add_zero] using v.pre m p.map_mem
  obtain ⟨c, e⟩ := l i j k
  have y : c ≠ 0 := fun x => r (by subst c; rw [zero_smul] at e; exact e.symm)
  obtain ⟨K, z, lead⟩ := w.exists_extension_equiv p m (n.rescale c y) (by
    simpa [HomotopyEquiv.rescale, Matrix.smul_mul] using e)
  refine ⟨z, ?_⟩
  simp [Upper, lead, Matrix.mul_assoc]

end Extension
end

end OAI.Geometry.Skein.Lee.Complexes.ChainComplex

namespace OAI.Geometry.Skein.Lee.Complexes.Matching

open Function Fintype Equiv Matching ColoringSystem Classical
open scoped Matrix BigOperators
noncomputable section
variable {A B V : Type} [Fintype A][Finite B] [Fintype V]
variable {M N : Matching A B}

lemma transpose_filtered {f : StateMatrix M N} {q} (i : f ∈ filteredMaps M N q) :
    f.transpose ∈ filteredMaps N M q := by
  let k : NaturalEquiv (pairSystem M N) (pairSystem N M) := {
    equiv := fun _ => let f (a : CompatiblePair M N _) := (⟨a.target, a.source, a.left_eq.symm, a.right_eq.symm⟩ : CompatiblePair N M _)
                 let g (a : CompatiblePair N M _) :=
                   (⟨a.target, a.source, a.left_eq.symm, a.right_eq.symm⟩ : CompatiblePair M N _)
                 ⟨f, g, fun _ => rfl, fun _ => rfl⟩
    natural := fun _ _ => rfl }
  obtain ⟨a, b⟩ := mem_filteredMaps_iff.mp i
  refine mem_filteredMaps_iff.mpr ⟨fun x y j => a y x (mt SameEnds.symm j), ?_⟩
  apply (mem_filtration_iff k _ (orbitCoordinates M N)).mpr
  suffices u : normalizedEntry f.transpose ∘ (k.equiv Bool)=normalizedEntry f by rw (transparency:=.default) [u];exact b
  ext t; change _/boundaryFactor t.target.L = _/boundaryFactor t.source.L; rw [← t.left_eq];rfl

namespace ThroughMatching
variable {s : A≃ B} (w : ThroughMatching M s) (p : Components N s V) (a : Colors V)

def loopMatrix (M : Matching A B) (p : Components N s V) (a : Colors V) : StateMatrix M N :=
  Matrix.of fun v u => if u.L = v.L then monomial a (p.loop v) else 0

omit [Finite B] in
@[simp] lemma pull_loopMatrix :
    (w.pairCoordinates p).pull (normalizedEntry (loopMatrix M p a)) =
      monomial (Sum.elim (undotted A) (Sum.elim Empty.elim a)) := by
  ext x
  set g := (w.pairCoordinates p).equiv Bool x with hg
  let U := x ∘ Sum.inl; let W := x ∘ Sum.inr ∘ Sum.inr
  have i : g.source.L = U := Matching.Components.left_extend w _ _; have l : p.loop g.target = W := p.loop_at ..
  change (if g.source.L = g.target.L then monomial a (p.loop g.target) else 0)/boundaryFactor g.source.L = _; rw [ite_eq_left g.left_eq, i, l]
  have h (u:Colors A) : monomial (undotted A) u=(boundaryFactor u)⁻¹ := by simp [monomial,boundaryFactor,undotted]
  rw [monomial_sum]; change _ = monomial (undotted A) U*monomial (Sum.elim Empty.elim a) _; rw [monomial_sum, h]; simp [div_eq_mul_inv, mul_comm, monomial]; rfl

include w in
omit [Finite B] in
lemma loopMatrix_filtered : loopMatrix M p a ∈ filteredMaps M N (degree a) :=
  mem_filteredMaps_iff.mpr ⟨fun _ _ u => ite_eq_right (mt (w.aligned p).mpr u), by
 rw (transparency:=.default) [knownFiltration (w.pairCoordinates p), Coordinates.filtration_eq_pullback,pull_loopMatrix]; apply monomial_mem_filtration; rw [degree_pair,degree_pair,degree_undotted]; have i : degree (Empty.elim:Empty→Color)=0 := by simp [degree]
 rw [i]; omega⟩

variable [DecidableEq V] [DecidableEq M.State] [DecidableEq N.State]

abbrev complement (a : Colors V) := fun i : V => !(a i)

omit [DecidableEq V] in
lemma degree_complement : degree (complement a) = -degree a := by
  unfold degree; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun i _ => by unfold complement; cases a i <;> decide)

include w in
omit [DecidableEq N.State] in
lemma loopMatrix_orthogonal (b : Colors V) :
    (loopMatrix M p (complement a)).transpose * loopMatrix M p b = if a = b then 1 else 0 := by
  ext x y; rw [Matrix.mul_apply, ← (p.coloringEquiv Bool).sum_comp]; simp only [sum_prod_type, Matrix.transpose_apply]
  by_cases e : x = y
  · subst y; rw [Finset.sum_eq_single x.L]
    · have i := coeff_monomial a b; simp_rw [coeff_apply] at i; simp only [loopMatrix, Matrix.of_apply, p.left_extend, p.loop_at,↓reduceIte, i]
      split <;> simp
    · intro f _ t; simp [loopMatrix, p.left_extend, Ne.symm t]
    simp
  rw [Finset.sum_eq_zero]; · split <;> simp [e];
  intro f _; by_cases d : x.L = f; · simp only [loopMatrix, Matrix.of_apply, p.left_extend, d, ite_eq_right (show y.L ≠ f from (d ▸ mt (fun x => (w.unique x).symm) e)), mul_zero, Finset.sum_const_zero]
  simp [loopMatrix, p.left_extend, d]

include w in
omit [DecidableEq M.State] in
lemma sum_loopMatrix :
    ∑ a : Colors V, loopMatrix M p a * (loopMatrix M p (complement a)).transpose = 1 := by
  ext u v
  have i (a : Colors V) :
      (loopMatrix M p a * (loopMatrix M p (complement a)).transpose) u v = if u.L =
        v.L then monomial a (p.loop u)*monomial (complement a) (p.loop v) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (w.extend u.L)]
    · simp [loopMatrix]
    · intro b _ i; simp [loopMatrix, show b.L ≠ u.L from fun x => i (w.unique (x.trans (w.left_extend _).symm))]
    simp
  simp_rw [Matrix.sum_apply, i]; by_cases v' : u.L = v.L
  · rw [Matrix.one_apply]; simp only [v', ↓reduceIte];
    let f : Colors V→ℂ := fun t => if t = p.loop v then 1 else 0
    have e (a:Colors V): coeff a f=monomial (complement a) (p.loop v):=by simp [coeff_apply,f,Finset.sum_ite_eq'];
    have g := congrFun (monomial_expansion f) (p.loop u)
    simp_rw [Finset.sum_apply, Pi.smul_apply, e, smul_eq_mul] at g
    simp only [show u = v ↔ p.loop u = p.loop v from ⟨fun x => x ▸ rfl,
          fun t => p.coloring_ext v' t⟩]
    exact (Finset.sum_congr rfl (fun _ _ => mul_comm ..)).trans g
  simp [v', show u ≠ v from mt (congrArg Coloring.L) v']

end ThroughMatching
end

end OAI.Geometry.Skein.Lee.Complexes.Matching
