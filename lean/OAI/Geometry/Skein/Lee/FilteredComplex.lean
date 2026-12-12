import OAI.Geometry.Skein.Lee.TangleMatrices

/-!
Filtered matrices on resolutions define tangle complexes. Horizontal composition and disjoint union
preserve chain homotopies and homotopy equivalences.
-/

namespace OAI.Geometry.Skein.Lee.Complexes

noncomputable section
open Function Equiv Fintype Classical
open scoped BigOperators Matrix

open Matching
variable (A B : Type)

structure GradedSum where
  Vertex : Type
  [finiteVertex : Fintype Vertex]
  resolution : Vertex→ Matching A B
  h : Vertex→ ℤ
  q : Vertex→ ℤ
attribute [instance] GradedSum.finiteVertex
namespace GradedSum
variable {A B} (F G H : GradedSum A B)

abbrev State := Σ i : F.Vertex, (F.resolution i).State

abbrev Maps := Matrix G.State F.State ℂ

abbrev row {F G : GradedSum A B} (f : Maps F G) (j i) :
    StateMatrix (F.resolution i) (G.resolution j) :=
  Matrix.of (fun t x => f ⟨j, t⟩ ⟨i, x⟩)

lemma by_row {f g : Maps F G} (h : ∀ j i, row f j i = row g j i) : f = g := by
  ext ⟨a, b⟩ ⟨c, d⟩; exact congrFun (congrFun (h a c) b) d

variable [Fintype A]

def HasHomologicalDegree (F G : GradedSum A B) (h : ℤ) (f : Maps F G) : Prop :=
  ∀ j i, G.h j ≠ h + F.h i → row f j i = 0

def Filtered (F G : GradedSum A B) (q : ℤ) (f : Maps F G) : Prop :=
  ∀ j i, row f j i ∈ Matching.filteredMaps _ _ (q + F.q i - G.q j)

variable {F G H}

omit [Fintype A] in
@[simp] lemma row_zero (j i) : row (0 : Maps F G) j i = 0 := rfl

omit [Fintype A] in
@[simp] lemma row_add (f g : Maps F G) (j i) : row (f+g) j i = row f j i+row g j i := rfl

omit [Fintype A] in
@[simp] lemma row_smul (c : ℂ) (f : Maps F G) (j i) : row (c • f) j i = c • row f j i := rfl

structure Bigraded (F G : GradedSum A B) (h q : ℤ) (f : Maps F G) : Prop where
  homological : HasHomologicalDegree F G h f
  filtered : Filtered F G q f

def filteredMaps (F G : GradedSum A B) (h q : ℤ) : Submodule ℂ (Maps F G) where
 carrier:={f| Bigraded F G h q f}
 zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => Submodule.zero_mem _⟩
 add_mem' {f g} a b := by
   change Bigraded F G h q _ at a b ⊢; exact ⟨fun j i t => by rw [row_add, a.homological j i t, b.homological j i t, add_zero], fun j i => row_add f g j i ▸ Submodule.add_mem _ (a.filtered j i) (b.filtered j i)⟩
 smul_mem' c f a := by
   change Bigraded F G h q _ at a ⊢; exact ⟨fun j i t => by rw [row_smul, a.homological _ _ t, smul_zero], fun j i => row_smul c f j i ▸ Submodule.smul_mem _ c (a.filtered j i)⟩

lemma mem_filteredMaps_iff {h q} {f : Maps F G} :
    f ∈ F.filteredMaps G h q ↔ Bigraded F G h q f := Iff.rfl

variable [Finite B]

lemma row_mul (f : Maps G H) (g : Maps F G) (j i) :
    row (f*g) j i=∑ l : G.Vertex, (row f j l)*(row g l i) := by
  ext a b; simp only [row, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]

lemma mul_filtered {f : Maps G H} {g : Maps F G} {h q k r} (p : f ∈ GradedSum.filteredMaps G H h q)
    (e : g ∈ GradedSum.filteredMaps F G k r) :
    f*g ∈ GradedSum.filteredMaps F H (h+k) (q+r) := by
  obtain ⟨w, v⟩ := GradedSum.mem_filteredMaps_iff.mp p; obtain ⟨t, s⟩ := GradedSum.mem_filteredMaps_iff.mp e
  refine GradedSum.mem_filteredMaps_iff.mpr ⟨fun j i o => ?_, fun j i => ?_⟩
  · rw [row_mul]; apply Finset.sum_eq_zero; intro l _; by_cases x : H.h j = h+G.h l; · rw [t l i (by omega), Matrix.mul_zero];
    rw [w j l x, Matrix.zero_mul]
  rw [row_mul]; apply Submodule.sum_mem; intro l _; rw [show q+r+F.q i-H.q j = q+G.q l-H.q j+(r+F.q i-G.q l) by abel]
  exact VerticalComposition.filtered (s l i) (v j l)

open Equiv.Perm
variable [DecidableEq F.State]

omit [Fintype A] [Finite B] in
lemma row_one (i : F.Vertex) [DecidableEq (F.resolution i).State] : row (1 : Maps F F) i i = 1 := by
  ext p q; simp [row, Matrix.one_apply]

omit [Fintype A] [Finite B] in
lemma row_off {i j : F.Vertex} (h : i ≠ j) : row (1 : Maps F F) i j = 0 := by
  ext a b; simp [row, h]

lemma one_filtered : (1 : Maps F F) ∈ GradedSum.filteredMaps F F 0 0 :=
  GradedSum.mem_filteredMaps_iff.mpr ⟨fun i j v => row_off (fun e => v (by simp [e])), fun i j => by
  by_cases i' : i = j
  · subst i; rw [row_one]; simpa using (Matching.identity_filtered (M := F.resolution j))
  rw [row_off i']; exact Submodule.zero_mem _ ⟩

end GradedSum

end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes

open Function Equiv Fintype Classical
open scoped BigOperators Matrix

noncomputable section
-- Common parity character in ℂ.
abbrev χ (i : ℤ) : ℂ := (-1)^i

lemma χ_add (h k : ℤ) : χ (h+k) = χ h * χ k := zpow_add₀ (by norm_num) _ _

@[simp] lemma χ_neg (h : ℤ) : χ (-h) = χ h := by unfold χ; rw [zpow_neg, ← inv_zpow];simp

@[simp] lemma χ_flat (h : ℤ) : χ h * χ h = 1 := by
  conv => lhs; lhs; rw [← χ_neg h]
  rw [← χ_add]; simp [χ]

@[simp] lemma χ_zero : χ 0 = 1 := rfl

@[simp] lemma χ_one : χ 1 = -1 := by simp [χ]

open GradedSum
variable (A B : Type) [Fintype A] [Finite B]

structure ChainComplex where
  gradedSum : GradedSum A B
  d : Maps gradedSum gradedSum
  d_filtered : d ∈ gradedSum.filteredMaps gradedSum 1 0
  d_sq_zero : d*d = 0

namespace ChainComplex
variable {A B} (M N K : ChainComplex A B)

abbrev Matrices := Maps M.gradedSum N.gradedSum

def homDifferential (M N : ChainComplex A B) (i : ℤ) : M.Matrices N →ₗ[ℂ] M.Matrices N where
  toFun a := N.d*a-χ i •(a*M.d)
  map_add' _ _:=by rw [Matrix.mul_add,Matrix.add_mul,smul_add];abel
  map_smul' k _:=by rw [Matrix.mul_smul,Matrix.smul_mul, RingHom.id_apply,smul_sub,smul_comm k]

lemma homDifferential_apply (i a) : homDifferential M N i a = N.d*a-χ i •(a*M.d) := rfl

lemma homDifferential_filtered (h q) {x} (i : x ∈ GradedSum.filteredMaps M.gradedSum N.gradedSum h
      q) :
    M.homDifferential N h x ∈ GradedSum.filteredMaps _ _ (h+1) q := by
  rw [homDifferential_apply]; apply Submodule.sub_mem
  · simpa only [zero_add, add_comm 1 h] using (mul_filtered N.d_filtered i)
  apply Submodule.smul_mem; simpa using (mul_filtered i M.d_filtered)

lemma homDifferential_sq_zero (i a) : homDifferential M N (i+1) (homDifferential M N i a) = 0 := by
  simp only [homDifferential_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, χ_add]
  simp [Matrix.mul_assoc, ← Matrix.mul_assoc N.d N.d _, N.d_sq_zero, M.d_sq_zero]

lemma homDifferential_mul (i j) (x : Matrices N K) (y : Matrices M N) :
    homDifferential M K (i+j) (x*y) = homDifferential N K i x *y +
      χ i •(x* homDifferential M N j y) := by
  simp only [homDifferential_apply, χ_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, Matrix.mul_assoc, smul_smul]; abel

abbrev filteredMaps (M N : ChainComplex A B) := M.gradedSum.filteredMaps N.gradedSum

def Hom (h q : ℤ) := ChainComplex.filteredMaps M N h q ⊓ LinearMap.ker (homDifferential M N h)

lemma mem_hom_iff {h q} {x} :
    x ∈ Hom M N h q ↔ x ∈ ChainComplex.filteredMaps M N h q ∧ M.homDifferential N h x = 0 := Iff.rfl

variable {M N K}

lemma mul_mem_hom {a b h q} {f g} (x : f ∈ Hom N K a b) (y : g ∈ Hom M N h q) :
    f*g ∈ Hom M K (a+h) (b+q) := by
  rw [mem_hom_iff] at *; refine ⟨mul_filtered x.1 y.1, ?_⟩; rw [homDifferential_mul, x.2, y.2]; simp

@[simp] lemma one_mem_hom [DecidableEq M.gradedSum.State] : (1 : Matrices M M) ∈ Hom M M 0 0 :=
  (mem_hom_iff ..).mpr ⟨one_filtered, by simp [homDifferential_apply]⟩

variable (M N)

def Homotopic (h q : ℤ) (a b : Matrices M N) :=
  ∃ x ∈ ChainComplex.filteredMaps M N (h-1) q, a-b = homDifferential M N (h-1) x

namespace Homotopic
variable {M N} {h q : ℤ} {a b c x y}

lemma refl (a : Matrices M N) : Homotopic M N h q a a := ⟨0, Submodule.zero_mem _, by simp⟩

lemma symm (d : Homotopic M N h q a b) : Homotopic M N h q b a := by
  obtain ⟨t, g, p⟩ := d; exact ⟨-t, Submodule.neg_mem _ g, by rw [map_neg, ←p]; abel ⟩

lemma trans (d : Homotopic M N h q a b) (e : Homotopic M N h q b c) : Homotopic M N h q a c := by
  obtain ⟨t, g, p⟩ := d; obtain ⟨u, k, j⟩ := e; exact ⟨_, Submodule.add_mem _ g k, by rw [map_add, ←p, ←j];abel⟩

lemma smul (d : Homotopic M N h q a b) (k : ℂ) : Homotopic M N h q (k•a) (k•b) := by
  obtain ⟨t, g, p⟩ := d; exact ⟨_, Submodule.smul_mem _ k g, by rw [map_smul, ←p, smul_sub]⟩

lemma mem_hom (u : Homotopic M N h q a b) (v : a ∈ Hom M N h q) : b ∈ Hom M N h q := by
  obtain ⟨f, k, j⟩ := u; have i : M.homDifferential N (h-1) f ∈ Hom M N h q := by
    apply (mem_hom_iff ..).mpr; simpa only [sub_add_cancel] using And.intro (M.homDifferential_filtered N (h-1) q k) (M.homDifferential_sq_zero N (h-1) f)
  rw [← j] at i; exact (show a-(a-b) = b by abel) ▸ Submodule.sub_mem _ v i

lemma precomp (u : Homotopic M N h q a b) {r t : ℤ} (y : x ∈ Hom K M r t) :
    Homotopic K N (h+r) (q+t) (a*x) (b*x) := by
  obtain ⟨f,k,j⟩:=u; obtain ⟨i,o⟩:=(mem_hom_iff ..).mp y; have t' : h-1+r=h+r-1:=by omega
  exact ⟨_, t' ▸ mul_filtered k i, by rw [← Matrix.sub_mul, j, ← t', homDifferential_mul, o]; simp⟩

lemma postcomp (u : Homotopic M N h q a b) {r t : ℤ} (y : x ∈ Hom N K r t) :
    Homotopic M K (r+h) (t+q) (x*a) (x*b) := by
  obtain ⟨f,k,j⟩:=u; obtain ⟨i,o⟩:=(mem_hom_iff ..).mp y; have t' : r+(h-1)=r+h-1:=by omega
  exact ⟨_, t' ▸ Submodule.smul_mem _ (χ r) (mul_filtered i k), by rw [← Matrix.mul_sub, j, ←t', map_smul, homDifferential_mul, o];simp [smul_smul]⟩

end Homotopic
end ChainComplex
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes.ChainComplex

open Function Classical
open scoped Matrix BigOperators

open GradedSum
noncomputable section
variable {A B : Type} [Fintype A] [Finite B] {M N K P : ChainComplex A B} {a b h q : ℤ}

lemma homotopic_comp_iff (k : Matrices N K) (l : Matrices K N) {i j : Matrices M N}
    (u : Homotopic N N 0 0 (l*k) (1 : Matrices N N))
    (v : k ∈ Hom N K a b) (w : l ∈ Hom K N (-a) (-b)) (t : i ∈ Hom M N h q) (s : j ∈ Hom M N h q) :
    Homotopic M K (a+h) (b+q) (k*i) (k*j) ↔ Homotopic M N h q i j := by
  refine ⟨fun e => ?_, fun e => Homotopic.postcomp e v⟩
  have p : Homotopic M N h q ((l*k)*i) ((l*k)*j) := by simpa only [neg_add_cancel_left, Matrix.mul_assoc] using e.postcomp w
  exact (by
    have i :=
      ((u.precomp t).symm.trans ((by simpa only [zero_add] using p) : Homotopic M N (0+h) (0+q) ((l*k)*i)
            ((l*k)*j))).trans (u.precomp s)
    simpa using i)

structure HomotopyEquiv (M N : ChainComplex A B) (h q : ℤ := 0) where
  forward : M.Matrices N
  inverse : N.Matrices M
  forward_mem : forward ∈ M.Hom N h q
  inverse_mem : inverse ∈ N.Hom M (-h) (-q)
  left_inv : Homotopic M M 0 0 (inverse*forward) 1
  right_inv : Homotopic N N 0 0 (forward*inverse) 1

namespace HomotopyEquiv
variable (f : HomotopyEquiv M N h q) (g : HomotopyEquiv N K a b)

def symm : HomotopyEquiv N M (-h) (-q) :=
  ⟨_, _, f.inverse_mem, by simpa only [neg_neg] using f.forward_mem, f.right_inv, f.left_inv⟩

lemma inverse_forward_mul (v : Matrices K M) (e : v ∈ Hom K M a b) :
    Homotopic K M a b (f.inverse* (f.forward*v)) v := by
  simpa only [Matrix.mul_assoc, Matrix.one_mul, zero_add] using f.left_inv.precomp e

lemma mul_inverse_forward (v : Matrices M K) (e : v ∈ Hom M K a b) :
    Homotopic M K a b (v*(f.inverse* f.forward)) v := by
  simpa only [Matrix.mul_one, add_zero] using f.left_inv.postcomp e

private lemma comp_inverse (x y) (u : x ∈ Hom M N h q) (v : y ∈ Hom N M (-h) (-q))
    (k : Homotopic M M 0 0 (y*x) 1) :
    Homotopic M M 0 0 ((y*g.inverse)*(g.forward*x)) 1 := by
  have e := (g.inverse_forward_mul x u).postcomp v; exact ((by simpa only [Matrix.mul_assoc, neg_add_cancel] using e) : Homotopic M M 0 0 ((y*g.inverse)*(g.forward*x)) (y*x)).trans k

def trans : HomotopyEquiv M K (h+a) (q+b) where
 forward := g.forward*f.forward
 inverse := f.inverse*g.inverse
 forward_mem := by simpa only [add_comm h a,add_comm q b] using mul_mem_hom g.forward_mem f.forward_mem
 inverse_mem:= by simpa only [neg_add] using mul_mem_hom f.inverse_mem g.inverse_mem
 left_inv := comp_inverse g f.forward f.inverse f.forward_mem f.inverse_mem f.left_inv
 right_inv := by
   have i := comp_inverse f.symm g.inverse g.forward g.inverse_mem (by simpa using g.forward_mem) g.right_inv; exact i

def refl (M : ChainComplex A B) : HomotopyEquiv M M 0 0 where
 forward := 1
 inverse := 1
 forward_mem := one_mem_hom
 inverse_mem:=by simp
 left_inv:=by simp;apply Homotopic.refl
 right_inv:=by simp;apply Homotopic.refl

end HomotopyEquiv
end

end OAI.Geometry.Skein.Lee.Complexes.ChainComplex

namespace OAI.Geometry.Skein.Lee.Complexes

open Matching GradedSum OrbitColoring Function Equiv Fintype Classical
open scoped BigOperators Matrix
noncomputable section
variable {A B C D : Type} [Fintype A][Fintype C][Finite B][Finite D]

structure MatchingOperation (A B C D : Type) [Fintype A][Finite B][Fintype C][Finite D] where
  obj (M : Matching A B) : Matching C D
  stateEmbedding (M : Matching A B) : (obj M).State ↪ M.State

  filtered {M N f q} : f ∈ Matching.filteredMaps M N q → (Matrix.of (fun i j => f (stateEmbedding N i) (stateEmbedding M j)) : StateMatrix (obj M) (obj N)) ∈ Matching.filteredMaps (obj M) (obj N) q
  preserves_mul {M N K : Matching A B} (g : StateMatrix N K) (f : StateMatrix M N) (s t : ℤ)
    (u : g ∈ Matching.filteredMaps N K s) (v : f ∈ Matching.filteredMaps M N t) :
    (Matrix.of (fun i j => g (stateEmbedding K i) (stateEmbedding N j)) : StateMatrix (obj N) (obj K)) *
      (Matrix.of (fun i j => f (stateEmbedding N i) (stateEmbedding M j)) : StateMatrix (obj M) (obj N)) = Matrix.of (fun i j => (g*f) (stateEmbedding K i) (stateEmbedding M j))

namespace MatchingOperation
variable (Z : MatchingOperation A B C D)

abbrev restrictMatrix {F G : Matching A B} (f : F.StateMatrix G) :
    (Z.obj F).StateMatrix (Z.obj G) :=
  Matrix.of (fun i j => f (Z.stateEmbedding G i) (Z.stateEmbedding F j))

variable (M : GradedSum A B)

def mapGradedSum : GradedSum C D := { Vertex := M.Vertex, resolution := Z.obj ∘ M.resolution, h := M.h, q := M.q }

abbrev embedState (i : (Z.mapGradedSum M).State) : M.State :=
  ⟨i.1, Z.stateEmbedding (M.resolution i.1) i.2⟩

lemma injective_embedState : Injective (Z.embedState M) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ t; unfold embedState at t; have h : i = j := (Sigma.mk.inj t).1; subst j
  congr; exact (Z.stateEmbedding _).injective (eq_of_heq (Sigma.mk.inj t).2)

variable {M} {N K : GradedSum A B}

def mapMatrix (M N : GradedSum A B) :
    Maps M N →ₗ[ℂ] Maps (Z.mapGradedSum M) (Z.mapGradedSum N) where
  toFun f := Matrix.of fun i j => f (Z.embedState N i) (Z.embedState M j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma mapMatrix_apply (f : Maps M N) (i j) :
    Z.mapMatrix M N f i j = f (Z.embedState _ i) (Z.embedState _ j) := rfl

lemma map_filtered {b h f} (t : f ∈ GradedSum.filteredMaps M N b h) :
    Z.mapMatrix M N f ∈ GradedSum.filteredMaps (Z.mapGradedSum M) (Z.mapGradedSum N) b h := by
  obtain ⟨i, j⟩ := GradedSum.mem_filteredMaps_iff.mp t
  refine GradedSum.mem_filteredMaps_iff.mpr ⟨fun u v e => ?_, fun a b => Z.filtered (j a b)⟩
  ext a c; exact congrFun (congrFun (i _ _ e) _) _

lemma mapMatrix_mul {a b} {f : Maps M N} {g : Maps N K} (x : Filtered M N a f)
    (y : Filtered N K b g) :
    Z.mapMatrix _ _ (g*f) = Z.mapMatrix _ _ g * Z.mapMatrix _ _ f := by
  apply by_row; intro i j
  have e := row_mul g f i j
  rw [row_mul]; ext p q
  simp only [Matrix.sum_apply]
  have k := congrFun (congrFun e (Z.stateEmbedding _ p)) (Z.stateEmbedding _ q); simp only [Matrix.sum_apply] at k
  refine k.trans ?_
  refine Finset.sum_congr rfl fun l t => congrFun (congrFun (Z.preserves_mul (row g i l)
        (row f l j) _ _ (y i l) (x l j)).symm p) q

lemma id (M : GradedSum A B) [DecidableEq M.State] [DecidableEq (Z.mapGradedSum M).State] :
    Z.mapMatrix M M 1 = 1 := by
  ext i j; rw [mapMatrix_apply]; simp [Matrix.one_apply, (Z.injective_embedState M).eq_iff]

open ChainComplex
variable {m n k : ChainComplex A B}

def mapComplex (m : ChainComplex A B) : ChainComplex C D := {
 gradedSum := Z.mapGradedSum m.gradedSum
 d := Z.mapMatrix _ _ m.d
 d_filtered := Z.map_filtered m.d_filtered
 d_sq_zero:= by rw [← Z.mapMatrix_mul (GradedSum.mem_filteredMaps_iff.mp m.d_filtered).filtered (GradedSum.mem_filteredMaps_iff.mp m.d_filtered).filtered,m.d_sq_zero,map_zero] }

lemma map_differential {a : ℤ} {b f} (u : f ∈ m.filteredMaps n a b) :
    Z.mapMatrix _ _ (m.homDifferential n a f) = (Z.mapComplex m).homDifferential (Z.mapComplex n) a
      (Z.mapMatrix _ _ f) := by
  erw [homDifferential_apply, homDifferential_apply, map_sub, map_smul, Z.mapMatrix_mul (GradedSum.mem_filteredMaps_iff.mp u).filtered (GradedSum.mem_filteredMaps_iff.mp n.d_filtered).filtered, Z.mapMatrix_mul (GradedSum.mem_filteredMaps_iff.mp m.d_filtered).filtered (GradedSum.mem_filteredMaps_iff.mp u).filtered];rfl

lemma map_mem_hom {a b f} (u : f ∈ Hom m n a b) :
    Z.mapMatrix _ _ f ∈ Hom (Z.mapComplex m) (Z.mapComplex n) a b := by
  rw [mem_hom_iff] at u; exact (mem_hom_iff ..).mpr ⟨Z.map_filtered u.1, by rw [← Z.map_differential u.1];exact u.2 ▸ map_zero _⟩

lemma map_homotopy {a b f g} (w : Homotopic m n a b f g) :
    Homotopic (Z.mapComplex m) (Z.mapComplex n) a b (Z.mapMatrix _ _ f) (Z.mapMatrix _ _ g) := by
  obtain ⟨t, u, i⟩ := w; exact ⟨_, Z.map_filtered u, (map_sub (Z.mapMatrix _ _) f g).symm.trans ((congrArg _ i).trans (Z.map_differential u)) ⟩

def mapEquiv {h q} (f : HomotopyEquiv m n h q) :
    HomotopyEquiv (Z.mapComplex m) (Z.mapComplex n) h q where
  forward := Z.mapMatrix _ _ f.forward
  inverse := Z.mapMatrix _ _ f.inverse
  forward_mem := Z.map_mem_hom f.forward_mem
  inverse_mem := Z.map_mem_hom f.inverse_mem
  left_inv := by
    have e := Z.map_homotopy f.left_inv; rw [Z.id, Z.mapMatrix_mul (GradedSum.mem_filteredMaps_iff.mp (((mem_hom_iff ..).mp f.forward_mem).1)).filtered (GradedSum.mem_filteredMaps_iff.mp (((mem_hom_iff ..).mp f.inverse_mem).1)).filtered] at e; exact e
  right_inv := by
    have e := Z.map_homotopy f.right_inv; rw [Z.id, Z.mapMatrix_mul (GradedSum.mem_filteredMaps_iff.mp (((mem_hom_iff ..).mp f.inverse_mem).1)).filtered (GradedSum.mem_filteredMaps_iff.mp (((mem_hom_iff ..).mp f.forward_mem).1)).filtered] at e; exact e

end MatchingOperation
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes

open GradedSum Matching Equiv Fintype Function Classical
open scoped BigOperators Matrix
noncomputable section
variable {A B C D E F : Type} [Fintype A] [Fintype C] [Fintype E] [Finite B][Finite D][Finite F]

structure TensorOperation (A B C D E F : Type) [Fintype A][Finite B][Fintype C][Finite D][Fintype
      E][Finite F] where
  obj (M : Matching A B) (N : Matching C D) : Matching E F
  stateEmbedding (M : Matching A B) (N : Matching C D) : (obj M N).State ↪ M.State × N.State
  filtered {M N X Y f g a b} : f ∈ M.filteredMaps N a→g ∈ X.filteredMaps Y b→
    Matrix.of (fun (i : (obj N Y).State) (j : (obj M X).State) => f (stateEmbedding N Y i).1 (stateEmbedding M X j).1 *g (stateEmbedding N Y i).2 (stateEmbedding M X j).2) ∈
      Matching.filteredMaps (obj M X) (obj N Y) (a+b)
  preserves_mul {M N K X Y P} (f : Matching.StateMatrix M N) (g : Matching.StateMatrix X Y) (k : Matching.StateMatrix N K) (r : Matching.StateMatrix Y P)
    (a b c d : ℤ) (_ : f ∈ M.filteredMaps N a) (_ : g ∈ X.filteredMaps Y b) (_ : k ∈ N.filteredMaps K c) (_ : r ∈ Y.filteredMaps P d) :
    let lift {M N : Matching A B} {X Y : Matching C D} (h : M.StateMatrix N) (s : X.StateMatrix Y) :
        Matching.StateMatrix (obj M X) (obj N Y) :=
      Matrix.of (fun i j => h (stateEmbedding N Y i).1 (stateEmbedding M X j).1*s (stateEmbedding N Y i).2 (stateEmbedding M X j).2)
    lift k r * lift f g = lift (k*f) (r*g)

namespace TensorOperation
variable (Z : TensorOperation A B C D E F)

def gradedTensor (M : GradedSum A B) (X : GradedSum C D) : GradedSum E F where
 Vertex := M.Vertex × X.Vertex
 finiteVertex := inferInstanceAs (Fintype (M.Vertex × X.Vertex))
 resolution i := Z.obj (M.resolution i.1) (X.resolution i.2)
 h i := M.h i.1+ X.h i.2
 q i := M.q i.1+ X.q i.2

variable {M N K : GradedSum A B} {X Y P : GradedSum C D}

def components (x : (Z.gradedTensor M X).State) : M.State × X.State :=
  (⟨x.1.1, (Z.stateEmbedding (M.resolution x.1.1) (X.resolution x.1.2) x.2).1⟩,
      ⟨x.1.2, (Z.stateEmbedding (M.resolution x.1.1) (X.resolution x.1.2) x.2).2⟩)

lemma components_injective : Injective (Z.components (M := M) (X := X)) := by
  rintro ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩ h
  have h₁ := congrArg (fun x : M.State × X.State => x.1) h; have h₂ := congrArg (fun x : M.State × X.State => x.2) h
  have r : a = c := (Sigma.mk.inj h₁).1; have k : b = d := (Sigma.mk.inj h₂).1; subst c; subst d
  congr; exact (Z.stateEmbedding (M.resolution a) (X.resolution b)).injective (Prod.ext (eq_of_heq (Sigma.mk.inj h₁).2) (eq_of_heq (Sigma.mk.inj h₂).2))

-- h records hom shift of second.
def gradedTensorMap (h : ℤ) (f : M.Maps N) (g : X.Maps Y) :
    Maps (Z.gradedTensor M X) (Z.gradedTensor N Y) :=
  Matrix.of (fun i j => χ (h*M.h j.1.1) * (f (Z.components i).1 (Z.components j).1*g
        (Z.components i).2 (Z.components j).2))

def lift (M N : Matching A B) (X Y : Matching C D) (f : StateMatrix M N) (g : StateMatrix X Y) :
    StateMatrix (Z.obj M X) (Z.obj N Y) :=
  Matrix.of fun i j => f (Z.stateEmbedding _ _ i).1 (Z.stateEmbedding _ _ j).1*g
    (Z.stateEmbedding _ _ i).2 (Z.stateEmbedding _ _ j).2

lemma row_mix (h) (f : M.Maps N) (g : X.Maps Y) (b : N.Vertex× Y.Vertex) (a : M.Vertex × X.Vertex) :
    row (Z.gradedTensorMap h f g) b a = χ (h*M.h a.1) • Z.lift _ _ _ _ (row f b.1 a.1)
      (row g b.2 a.2) := rfl

lemma lift_zero (M N : Matching A B) {U V : Matching C D} (f : U.StateMatrix V) :
    Z.lift M N U V 0 f = 0 := by
  ext; simp [lift]

lemma lift_zero' {M N : Matching A B} (U V : Matching C D) (f : M.StateMatrix N) :
    Z.lift M N U V f 0 = 0 := by
  ext; simp [lift]

lemma tensor_filtered {h q a b f g} (u : f ∈ M.filteredMaps N h q) (i : g ∈ X.filteredMaps Y a b) :
    Z.gradedTensorMap a f g ∈ GradedSum.filteredMaps (Z.gradedTensor M X) (Z.gradedTensor N Y) (h+a)
      (q+b) := by
  obtain ⟨l, j⟩ := GradedSum.mem_filteredMaps_iff.mp u; obtain ⟨w, k⟩ := GradedSum.mem_filteredMaps_iff.mp i; apply GradedSum.mem_filteredMaps_iff.mpr
  refine { homological := fun o r e => ?_, filtered := fun t r => ?_ }
  · by_cases t : N.h o.1 = h+M.h r.1
    · change _+_ ≠ h+a+(_+_) at e; change (N.h o.1+Y.h o.2) ≠ h+a+(M.h r.1+X.h r.2) at e
      have z : Y.h o.2≠ a+ X.h r.2:=by omega
      change row (Z.gradedTensorMap a f g) (show N.Vertex × Y.Vertex from o) (show M.Vertex ×
          X.Vertex from r) = 0
      rw (transparency := .default) [Z.row_mix]; rw [w _ _ z, Z.lift_zero', smul_zero]; rfl
    rw (transparency := .default) [Z.row_mix]; rw [l _ _ t, Z.lift_zero, smul_zero]; rfl
  · rw (transparency := .default) [Z.row_mix]; apply Submodule.smul_mem
    change Z.lift _ _ _ _ _ _ ∈ Matching.filteredMaps _ _ (q+b+(M.q _+X.q _)-(N.q _ + Y.q _))
    rw [show q+b+(M.q r.1+X.q r.2)-(N.q t.1+Y.q t.2) = q+M.q r.1-N.q t.1+(b+X.q r.2-Y.q t.2) from by abel]; exact Z.filtered (j _ _) (k _ _)

lemma total {T L : Type*} [Fintype T] [Fintype L] {M N : Matching A B} {X Y : Matching C D}
    (f : T → StateMatrix M N) (g : L→ StateMatrix X Y) (x y : ℂ) :
    ∑ a, ∑ b, (x • y • lift Z M N X Y (f a) (g b)) = x • y • lift Z M N X Y (∑ a, f a)
      (∑ b, g b) := by
  ext p q; simp only [lift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma interchange {f : M.Maps N} {g : X.Maps Y} {k : N.Maps K} {r : Y.Maps P} {a b c d h q i j : ℤ}
    (x : f ∈ M.filteredMaps N h a)(w : g ∈ X.filteredMaps Y q b)(l : k ∈ N.filteredMaps K i c)(v :
        r ∈ Y.filteredMaps P j d) :
    Z.gradedTensorMap j k r * Z.gradedTensorMap q f g = χ (j*h) • Z.gradedTensorMap (j+q) (k*f)
      (r*g) := by
  have V (u : M.Vertex × X.Vertex) (t : N.Vertex × Y.Vertex) (s : K.Vertex × P.Vertex) :
      row (Z.gradedTensorMap j k r) s t * row (Z.gradedTensorMap q f g) t u =
        χ (j*h) • χ ((j+q)* M.h u.1) •
      Z.lift _ _ _ _ (row k s.1 t.1 * row f t.1 u.1) (row r s.2 t.2* row g t.2 u.2) := by
    by_cases a : N.h t.1 = h+M.h u.1
    · rw [row_mix, row_mix]; rw (transparency := .default) [Matrix.smul_mul, Matrix.mul_smul, show Z.lift _ _ _ _ (row k s.1 t.1) (row r s.2 t.2) * Z.lift _ _ _ _ (row f t.1 u.1) (row g t.2 u.2) = Z.lift _ _ _ _ _ _ from Z.preserves_mul (row f t.1 u.1) (row g t.2 u.2) (row k s.1 t.1) (row r s.2 t.2) _ _ _ _ ((GradedSum.mem_filteredMaps_iff.mp x).filtered ..) ((GradedSum.mem_filteredMaps_iff.mp w).filtered ..) ((GradedSum.mem_filteredMaps_iff.mp l).filtered ..) ((GradedSum.mem_filteredMaps_iff.mp v).filtered ..)]
      rw [smul_smul, smul_smul, ←χ_add, ←χ_add, a]; congr 2;ring
    rw [row_mix, row_mix, (GradedSum.mem_filteredMaps_iff.mp x).homological _ _ a, lift_zero, Matrix.mul_zero, lift_zero]; simp (config := {zetaDelta := true}); rw (transparency := .default) [Matrix.mul_zero]
  apply by_row; rintro ⟨t, y⟩ ⟨s, e⟩
  erw [row_mul, row_smul]; rw (transparency := .default) [sum_prod_type, row_mix]; simp_rw [V (s, e)]
  rw [row_mul, row_mul]; exact Z.total (fun i => GradedSum.row k t i * GradedSum.row f i s) (fun i => GradedSum.row r y i * GradedSum.row g i e) _ _

end TensorOperation
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes.TensorOperation

open Matching GradedSum ChainComplex Equiv Fintype Function Classical
open scoped BigOperators Matrix
noncomputable section
variable {A B C D E F : Type} [Fintype A] [Fintype C] [Fintype E] [Finite B] [Finite D] [Finite F]
variable (Z : TensorOperation A B C D E F)
section
variable {M N : GradedSum A B} {X Y : GradedSum C D}

@[simp] lemma tensor_zero_left (f : X.Maps Y) (h) : Z.gradedTensorMap h (0 : Maps M N) f = 0 := by
  ext; simp [gradedTensorMap]

@[simp] lemma tensor_zero_right (f : M.Maps N) (h) : Z.gradedTensorMap h f (0 : Maps X Y) = 0 := by
  ext; simp [gradedTensorMap]

def mapPair (h : ℤ) (M N : GradedSum A B) (X Y : GradedSum C D) :
    Maps M N →ₗ[ℂ] Maps X Y→ₗ[ℂ] Maps (Z.gradedTensor M X) (Z.gradedTensor N Y) :=
 LinearMap.mk₂ ℂ (fun f g => Z.gradedTensorMap h f g) (by intros; ext; simp [gradedTensorMap, mul_add, add_mul]) (by intros; ext; simp [gradedTensorMap]; ring)
   (by intros; ext; simp [gradedTensorMap, mul_add]) (by intros; ext; simp [gradedTensorMap];ring)

@[simp] lemma tensor_smul_left (k : ℂ) (h) (f : Maps M N) (g : Maps X Y) :
    Z.gradedTensorMap h (k•f) g = k•Z.gradedTensorMap h f g :=
  map_smul ((Z.mapPair h M N X Y).flip g) k f

@[simp] lemma tensor_smul_right (k : ℂ) (h) (f : Maps M N) (g : Maps X Y) :
    Z.gradedTensorMap h f (k•g) = k•Z.gradedTensorMap h f g :=
  map_smul (Z.mapPair h M N X Y f) k g

@[simp] lemma tensor_sub_right (h) (f : Maps M N) (g g' : Maps X Y) :
    Z.gradedTensorMap h f (g-g') = Z.gradedTensorMap h f g-Z.gradedTensorMap h f g' :=
  map_sub (Z.mapPair h M N X Y f) _ _

@[simp] lemma tensor_sub_left (h) (f f' : Maps M N) (g : Maps X Y) :
    Z.gradedTensorMap h (f-f') g = Z.gradedTensorMap h f g-Z.gradedTensorMap h f' g :=
  map_sub ((Z.mapPair h M N X Y).flip g) _ _

lemma tensor_id (M : GradedSum A B) (X : GradedSum C D) [DecidableEq M.State] [DecidableEq X.State]
    [DecidableEq (Z.gradedTensor M X).State] :
    Z.gradedTensorMap 0 (1 : M.Maps M) (1 : X.Maps X) = 1 := by
  ext i j; rw [Matrix.one_apply]; by_cases f : i = j; · subst i; simp [gradedTensorMap];
  rw [ite_eq_right f]; simp only [gradedTensorMap, Matrix.of_apply, zero_mul, χ_zero, one_mul]; apply mul_eq_zero.mpr
  by_cases g : (Z.components i).1 = (Z.components j).1
  · right; rw [Matrix.one_apply]; exact ite_eq_right (fun k => f (Z.components_injective (Prod.ext g k)))
  exact Or.inl (by rw [Matrix.one_apply]; exact ite_eq_right g)

end
variable {M N K : ChainComplex A B} {X Y P : ChainComplex C D}

private abbrev tensorDifferential (M : ChainComplex A B) (X : ChainComplex C D) :=
  Z.gradedTensorMap 0 M.d (1 : X.Matrices X) + Z.gradedTensorMap 1 (1 : M.Matrices M) X.d

def tensorComplex (M : ChainComplex A B) (X : ChainComplex C D) : ChainComplex E F where
 gradedSum := Z.gradedTensor M.gradedSum X.gradedSum
 d := tensorDifferential Z M X
 d_filtered := Submodule.add_mem _ (by simpa using (Z.tensor_filtered M.d_filtered one_filtered : _)) (by simpa using (Z.tensor_filtered one_filtered X.d_filtered : _))
 d_sq_zero := by
   unfold tensorDifferential; rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Z.interchange M.d_filtered one_filtered M.d_filtered one_filtered, Z.interchange one_filtered X.d_filtered M.d_filtered one_filtered, Z.interchange M.d_filtered one_filtered one_filtered X.d_filtered, Z.interchange one_filtered X.d_filtered one_filtered X.d_filtered]; simp [M.d_sq_zero, X.d_sq_zero]

lemma tensor_d (M : ChainComplex A B) (X : ChainComplex C D) :
    (Z.tensorComplex M X).d = Z.gradedTensorMap 0 M.d (1 : X.Matrices X)+Z.gradedTensorMap 1
      (1 : M.Matrices M) X.d := rfl

theorem homDifferential_tensor {h j a b} {f : M.Matrices N} {g : X.Matrices Y}
    (i : f ∈ M.filteredMaps N h a) (k : g ∈ X.filteredMaps Y j b) :
    ChainComplex.homDifferential (Z.tensorComplex M X) (Z.tensorComplex N Y) (h+j)
      (Z.gradedTensorMap j f g) = Z.gradedTensorMap j (ChainComplex.homDifferential M N h f) g+ χ
      h • Z.gradedTensorMap (j+1) f (ChainComplex.homDifferential X Y j g) := by
  rw [homDifferential_apply]; change tensorDifferential Z N Y * Z.gradedTensorMap j f g- χ (h+j) • (Z.gradedTensorMap j f g * tensorDifferential Z M X) = Z.gradedTensorMap j _ _ + χ h • Z.gradedTensorMap (j+1) _ _
  unfold tensorDifferential; rw [Matrix.add_mul, Matrix.mul_add, Z.interchange i k N.d_filtered one_filtered, Z.interchange i k one_filtered Y.d_filtered, Z.interchange M.d_filtered one_filtered i k, Z.interchange one_filtered X.d_filtered i k]
  erw [homDifferential_apply]; simp [χ_add, smul_add, smul_sub, add_comm 1 j, smul_smul, mul_assoc]; abel

lemma tensor_mem_hom {f : M.Matrices N} {g : X.Matrices Y} {h a k b} (i : f ∈ M.Hom N h a)
    (x : g ∈ X.Hom Y k b) :
    Z.gradedTensorMap k f g ∈ Hom (Z.tensorComplex M X) (Z.tensorComplex N Y) (h+k) (a+b) := by
  obtain ⟨l, e⟩ := (mem_hom_iff ..).mp i; obtain ⟨u, v⟩ := (mem_hom_iff ..).mp x
  exact (mem_hom_iff ..).mpr ⟨Z.tensor_filtered l u, by rw [Z.homDifferential_tensor l u, e, v]; simp; rfl⟩

lemma homotopic_left {f f' : M.Matrices N} {g : X.Matrices Y} {h a k b} (i : M.Homotopic N h a f f')
    (x : g ∈ X.Hom Y k b) :
    Homotopic (Z.tensorComplex M X) (Z.tensorComplex N Y) (h+k) (a+b) (Z.gradedTensorMap k f g)
      (Z.gradedTensorMap k f' g) := by
  obtain ⟨l, e⟩ := (mem_hom_iff ..).mp x; obtain ⟨v, r, t⟩ := i
  refine ⟨_, (show h-1+k = h+k-1 from by omega) ▸ Z.tensor_filtered r l, ?_⟩
  rw (transparency := .default) [show h+k-1 = h-1+k from by omega, Z.homDifferential_tensor r l, e, ←Z.tensor_sub_left, t]; simp; rfl

lemma homotopic_right {f : M.Matrices N} {g g' : X.Matrices Y} {h a k b} (i : f ∈ Hom M N h a)
    (x : X.Homotopic Y k b g g') :
    Homotopic (Z.tensorComplex M X) (Z.tensorComplex N Y) (h+k) (a+b) (Z.gradedTensorMap k f g)
      (Z.gradedTensorMap k f g') := by
  obtain ⟨l, e⟩ := (mem_hom_iff ..).mp i; obtain ⟨v, r, t⟩ := x
  refine ⟨_, (show h+(k-1) = h+k-1 from by omega) ▸ Submodule.smul_mem _ (χ h)
      (Z.tensor_filtered l r), ?_⟩
  rw (transparency := .default) [map_smul, show h+k-1 = h+(k-1) from by omega, Z.homDifferential_tensor l r, e, ← Z.tensor_sub_right, t]; simp; rw (transparency := .default) [smul_smul, χ_flat, one_smul]

-- Comparing products across a pasted shift. include signs on inverse.
def pairHomotopyEquiv {h a k b} (f : HomotopyEquiv M N h a) (g : HomotopyEquiv X Y k b) :
    HomotopyEquiv (Z.tensorComplex M X) (Z.tensorComplex N Y) (h+k) (a+b) where
 forward := Z.gradedTensorMap k f.forward g.forward
 inverse := χ (k*h) • Z.gradedTensorMap (-k) f.inverse g.inverse
 forward_mem := Z.tensor_mem_hom f.forward_mem g.forward_mem
 inverse_mem:= by rw [neg_add,neg_add]; exact Submodule.smul_mem _ _ (Z.tensor_mem_hom f.inverse_mem g.inverse_mem)
 left_inv := by
   have i :=
     Z.interchange ((mem_hom_iff ..).mp f.forward_mem).1 ((mem_hom_iff ..).mp g.forward_mem).1
       ((mem_hom_iff ..).mp f.inverse_mem).1 ((mem_hom_iff ..).mp g.inverse_mem).1
   have l : (χ (k*h) • Z.gradedTensorMap (-k) f.inverse g.inverse)*Z.gradedTensorMap k f.forward g.forward=Z.gradedTensorMap 0 (f.inverse* f.forward) (g.inverse*g.forward) := by rw [Matrix.smul_mul,i,neg_mul, χ_neg,smul_smul,χ_flat,one_smul, neg_add_cancel]
   have d : g.inverse*g.forward ∈ X.Hom X 0 0 := by simpa using mul_mem_hom g.inverse_mem g.forward_mem
   have w := (homotopic_left Z f.left_inv d).trans (Z.homotopic_right one_mem_hom g.left_inv)
   rw [Z.tensor_id] at w
   apply Eq.mp _ (by simpa only [add_zero] using w : Homotopic _ _ 0 0 _ _)
   congr 1; exact l.symm
 right_inv := by
   have i :=
     Z.interchange ((mem_hom_iff ..).mp f.inverse_mem).1 ((mem_hom_iff ..).mp g.inverse_mem).1
       ((mem_hom_iff ..).mp f.forward_mem).1 ((mem_hom_iff ..).mp g.forward_mem).1
   have l : Z.gradedTensorMap k f.forward g.forward * (χ (k*h) • Z.gradedTensorMap (-k) f.inverse g.inverse)=Z.gradedTensorMap 0 (f.forward* f.inverse) (g.forward*g.inverse) := by rw [Matrix.mul_smul,i,mul_neg, χ_neg,smul_smul,χ_flat,one_smul, add_neg_cancel]
   have d : g.forward*g.inverse∈ Y.Hom Y 0 0 := by simpa using mul_mem_hom g.forward_mem g.inverse_mem
   have w := (homotopic_left Z f.right_inv d).trans (Z.homotopic_right one_mem_hom g.right_inv)
   rw [Z.tensor_id] at w
   apply Eq.mp _ (by simpa only [add_zero] using w : Homotopic _ _ 0 0 _ _)
   congr 1; exact l.symm

end

end OAI.Geometry.Skein.Lee.Complexes.TensorOperation

namespace OAI.Geometry.Skein.Lee.Complexes

open Matching GradedSum Equiv Fintype Function Classical
open scoped BigOperators Matrix
noncomputable section
variable {A B : Type} [Fintype A][Finite B]

namespace WeightedEmbedding
variable {α β γ : Type} [Fintype α][Fintype β][Fintype γ]

def matrix (e : α ↪ β) (m : α→ ℂ) : Matrix β α ℂ := Matrix.of fun b a => if e a = b then m a else 0

omit [Fintype α] [Fintype β] in
lemma matrix_comp (e : α ↪ β) (m : α → ℂ) (a) (b : β) :
    matrix e m b a = if e a = b then m a else 0 := rfl

omit [Fintype α] [Fintype β] in
@[simp] lemma matrix_apply (e : α ↪ β) (m : α → ℂ) (a) : matrix e m (e a) a = m a := ite_eq_left rfl

omit [Fintype γ] in
omit [Fintype α] in
lemma mul_matrix (f : Matrix γ β ℂ) (e : α↪β) (m : α→ ℂ) (x y) :
    (f*matrix e m) x y = f x (e y)*m y := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (e y)]; · rw [matrix_apply]
  · intro b _ i; rw [matrix_comp, ite_eq_right (Ne.symm i), mul_zero]
  simp

omit [Fintype γ] in
omit [Fintype β] in
lemma matrix_mul (f : Matrix α γ ℂ) (e : α↪β) (m y x) : (matrix e m*f) (e x) y = m x*f x y := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single x]; · rw [matrix_apply]
  · intro b _ i; rw [matrix_comp, ite_eq_right (e.injective.ne i), zero_mul]
  simp

end WeightedEmbedding

structure GradedEquiv (M N : GradedSum A B) (h q : ℤ := 0) where
 vertexEquiv : M.Vertex ≃ N.Vertex
 localEquiv (i) : ColoringEquiv (M.resolution i) (N.resolution (vertexEquiv i))
 degree (i) : N.h (vertexEquiv i) = M.h i+h
 quantumDegree (i) : N.q (vertexEquiv i) = M.q i+q
 scale (i : M.Vertex) : ℂ := 1
 scale_ne_zero (i) : scale i≠0 := by simp

namespace GradedEquiv
open WeightedEmbedding
variable {M N : GradedSum A B} {h q} (z : GradedEquiv M N h q)

def stateEquiv : M.State ≃ N.State := sigmaCongr z.vertexEquiv fun i => (z.localEquiv i).val

omit [Fintype A] [Finite B] in
lemma stateEquiv_apply (a : M.Vertex) (b) :
    z.stateEquiv ⟨a, b⟩ = (⟨z.vertexEquiv a, (z.localEquiv a).val b⟩ : N.State) := rfl

def forwardMap := matrix z.stateEquiv.toEmbedding (fun t => z.scale t.fst)

def inverseMap :=
  matrix z.stateEquiv.symm.toEmbedding (fun t => (z.scale (z.vertexEquiv.symm t.fst))⁻¹)

omit [Fintype A] [Finite B] in
lemma forward_eq_zero (a b) (x : a ≠ z.stateEquiv b) : z.forwardMap a b = 0 := by
  unfold forwardMap;rw [matrix_comp]; exact ite_eq_right (Ne.symm x)

omit [Fintype A] [Finite B] in
lemma forward_apply (a) : z.forwardMap (z.stateEquiv a) a = z.scale a.fst := matrix_apply ..

omit [Fintype A] [Finite B] in
lemma inverse_apply (a) : z.inverseMap a (z.stateEquiv a) = (z.scale a.fst)⁻¹ := by
  unfold inverseMap; rw [matrix_comp, coe_toEmbedding, ite_eq_left (z.stateEquiv.symm_apply_apply a)]; cases a; rw [stateEquiv_apply]; simp

lemma forward_mul (v : Maps N M) (i j) :
    (z.forwardMap * v) (z.stateEquiv i) j = z.scale i.fst *v i j :=
  matrix_mul ..

lemma inverse_identities [DecidableEq M.State] [DecidableEq N.State] :
    z.forwardMap * z.inverseMap = 1 ∧ z.inverseMap * z.forwardMap = 1 := by
  classical
  constructor
  · ext x y; obtain ⟨x, rfl⟩ := z.stateEquiv.surjective x; obtain ⟨y, rfl⟩ := z.stateEquiv.surjective y; rw [forward_mul]; by_cases h : x = y; · subst x; simp [z.inverse_apply, z.scale_ne_zero];
    unfold inverseMap; rw [matrix_comp, ite_eq_right (show ¬_ from ?_)]; · simp [z.stateEquiv.injective.ne h]
    exact fun i => h ((z.stateEquiv.symm_apply_apply y).symm.trans i).symm
  ext x y; unfold forwardMap; rw [mul_matrix]; by_cases h : x = y; · subst x; change inverseMap _ _ (z.stateEquiv _) *_ = _; simp [z.inverse_apply, z.scale_ne_zero];
  unfold inverseMap; rw [matrix_comp, ite_eq_right (show ¬_ from ?_)]; · simp [h]
  intro k; exact h (k.symm.trans (z.stateEquiv.symm_apply_apply y))

lemma sizes (y z : Matching A B) (e : y.ColoringEquiv z) :
    matrix (show y.State ↪ z.State from e.val.toEmbedding) (fun _ => 1) ∈
      Matching.filteredMaps y z 0 := by
  let i : y.State ≃ z.State := e.val
  convert e.pullback_filtered (ColoringEquiv.refl z) identity_filtered using 1
  ext x y
  rw [matrix_comp]; change (if i y = x then 1 else 0) = (1 : Matrix _ _ ℂ) x (i y)
  simp only [Matrix.one_apply]; split <;> rename_i h
  all_goals first | rw [ite_eq_left h.symm] | rw [ite_eq_right (Ne.symm h)]

lemma forward_filtered : z.forwardMap ∈ GradedSum.filteredMaps M N h q := by
  have away {a b} (t : a ≠ z.vertexEquiv b) :
      GradedSum.row (F := M) (G := N) z.forwardMap a b = 0 := by
    ext i j; exact z.forward_eq_zero _ _ (fun e => t (congrArg Sigma.fst e))
  apply GradedSum.mem_filteredMaps_iff.mpr; constructor
  · intro i j u; exact away (fun e => u (by rw [e, z.degree, add_comm]))
  intro i j; by_cases s : i = z.vertexEquiv j; swap; · rw [away s]; exact Submodule.zero_mem _
  subst i; let e : (M.resolution j).State≃ (N.resolution (z.vertexEquiv j)).State := (z.localEquiv j).val
  have v :
      row z.forwardMap (z.vertexEquiv j) j = z.scale j • matrix e.toEmbedding (fun _ => 1) := by
    ext x y; change z.forwardMap ⟨_, x⟩ ⟨_, y⟩ = z.scale j • matrix e.toEmbedding _ x y; unfold forwardMap; rw [matrix_comp, matrix_comp]
    simp only [Equiv.coe_toEmbedding]; rw [z.stateEquiv_apply]
    split <;> rename_i t <;> first | simp [show e y=x from eq_of_heq (Sigma.mk.inj t).2] | simp [show e y≠x from fun u=>t (congrArg (Sigma.mk (z.vertexEquiv j)) u)]
  rw [v, z.quantumDegree, add_comm q, sub_self]; exact Submodule.smul_mem _ _ (sizes ..)

lemma inverse_filtered : z.inverseMap ∈ GradedSum.filteredMaps N M (-h) (-q) := by
  have away (i j) (t : j ≠ z.vertexEquiv i) : row (F := N) (G := M) z.inverseMap i j = 0 := by
    ext a b; change z.inverseMap ⟨i, a⟩ ⟨j, b⟩ = _; unfold inverseMap; rw [matrix_comp, ite_eq_right ?_]; rfl
    intro w; apply t; exact congrArg Sigma.fst ((Equiv.symm_apply_eq z.stateEquiv).mp w)
  refine GradedSum.mem_filteredMaps_iff.mpr ⟨fun i j p => away i j (fun e => p (by rw [e, z.degree]; omega)), fun i j => ?_⟩
  by_cases t : j = z.vertexEquiv i
  · subst j; let e : (M.resolution i).State ≃ (N.resolution (z.vertexEquiv i)).State := (z.localEquiv i).val
    have u :
        row z.inverseMap i (z.vertexEquiv i) = (z.scale i)⁻¹ • matrix e.symm.toEmbedding
          (fun _ => 1) := by
      ext a b; obtain ⟨b, rfl⟩ := e.surjective b; by_cases t : a = b
      · subst b; change z.inverseMap ⟨i, a⟩ (z.stateEquiv ⟨i, a⟩) = _ * matrix _ _ a (e a); simp only [inverse_apply, matrix_comp, coe_toEmbedding, symm_apply_apply, ↓reduceIte, mul_one]
      change z.inverseMap (Sigma.mk i a) (z.stateEquiv ⟨i, b⟩) = (_ : ℂ) • matrix _ _ a (e b)
      simp only [inverseMap, matrix_comp, coe_toEmbedding, symm_apply_apply, ite_eq_right (Ne.symm t)]; split; · rename_i h; exact False.elim (t (eq_of_heq (Sigma.mk.inj h.symm).2))
      rw [smul_zero]
    rw [u, z.quantumDegree, show -q+(M.q i+q)-M.q i = 0 from by abel]; exact Submodule.smul_mem _ _ (sizes _ _ (z.localEquiv i).symm)
  rw [away i j t]; exact Submodule.zero_mem _

open ChainComplex

variable {U V : ChainComplex A B} (s : GradedEquiv U.gradedSum V.gradedSum h q)

lemma forward_mem_hom (d : ∀ i j, V.d (s.stateEquiv i) (s.stateEquiv j) * s.scale j.fst =
      χ h*(s.scale i.fst*U.d i j)) :
    s.forwardMap ∈ Hom U V h q := by
  apply (mem_hom_iff ..).mpr; refine ⟨s.forward_filtered, sub_eq_zero.mpr ?_⟩
  ext i j; obtain ⟨i, rfl⟩ := s.stateEquiv.surjective i
  change (V.d * s.forwardMap) _ _ = (χ h : ℂ) * ((s.forwardMap*U.d) _ _)
  unfold forwardMap; exact (mul_matrix ..).trans ((d i j).trans (congrArg (χ h * ·) (matrix_mul U.d s.stateEquiv.toEmbedding (fun t : U.gradedSum.State => s.scale t.fst) j i).symm))

def homotopyEquiv (d : s.forwardMap ∈ U.Hom V h q) : HomotopyEquiv U V h q where
 forward := s.forwardMap
 inverse := s.inverseMap
 forward_mem := d
 inverse_mem := by
   apply (mem_hom_iff ..).mpr; refine ⟨s.inverse_filtered, ?_⟩
   have l := U.homDifferential_mul V U (-h) h s.inverseMap s.forwardMap
   rw [s.inverse_identities.2, d |> (mem_hom_iff ..).mp |>.2, neg_add_cancel,
       ( (mem_hom_iff ..).mp (ChainComplex.one_mem_hom (M := U))).2, Matrix.mul_zero, smul_zero,
       add_zero] at l
   suffices x : ChainComplex.homDifferential V U (-h) s.inverseMap * s.forwardMap = 0 by
      have h := congrArg (· * s.inverseMap) x
      rw [Matrix.mul_assoc, s.inverse_identities.1] at h; simpa using h
   exact l.symm
 left_inv:= by rw [s.inverse_identities.2]; apply Homotopic.refl
 right_inv:= by rw [s.inverse_identities.1]; apply Homotopic.refl

end GradedEquiv
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes

open Matching GradedSum Equiv Fintype Function Classical
open scoped BigOperators Matrix
noncomputable section
variable {A B C D E F G H : Type} [Fintype A][Fintype C][Fintype E] [Fintype G]
    [Finite B] [Finite D] [Finite F] [Finite H]
namespace MatchingOperation

def comp (U : MatchingOperation A B C D) (V : MatchingOperation C D E F) :
    MatchingOperation A B E F where
  obj x := V.obj (U.obj x)
  stateEmbedding x := (V.stateEmbedding (U.obj x)).trans (U.stateEmbedding x)
  filtered := fun h => V.filtered (U.filtered h)
  preserves_mul {_M _N _K} g f s t h i := (V.preserves_mul (U.restrictMatrix g) (U.restrictMatrix f) _ _ (U.filtered h) (U.filtered i)).trans
    (congrArg V.restrictMatrix (U.preserves_mul g f s t h i))

def trace (A B W : Type) [Fintype A][Finite B][Fintype W] : MatchingOperation (A⊕W) (B⊕W) A B where
 obj x := x.traceMatching
 stateEmbedding x := ⟨Matching.untraceColoring (A := A) (B := B) (U := Bool) (W := W) x, Matching.injective_untrace _⟩
 filtered h := traceMatrix_filtered h
 preserves_mul g f _s _t _h i := (traceMatrix_mul (M := _) (F := _) (g := g) (f := f) (Matching.mem_filteredMaps_iff.mp i).1).symm

def rename (a : A≃ C) (b : B≃D) : MatchingOperation A B C D where
 obj M := M.rename a b
 stateEmbedding M := (((M.renameEquiv a b).colorEquiv Bool).symm : _).toEmbedding
 filtered {M N g q} h := (M.renameEquiv a b).symm.pullback_filtered (N.renameEquiv a b).symm h
 preserves_mul {M N K} g f s t h i := by
   let T : (N.rename a b).State ≃ N.State := ((N.renameEquiv a b).colorEquiv Bool).symm
   ext x y
   rw [Matrix.mul_apply]
   exact Equiv.sum_comp T (fun u : N.State => g (((K.renameEquiv a b).colorEquiv Bool).symm x) u *f
       u (((M.renameEquiv a b).colorEquiv Bool).symm y))

end MatchingOperation
namespace TensorOperation

def postcompose (U : TensorOperation A B C D E F) (V : MatchingOperation E F G H) :
    TensorOperation A B C D G H where
 obj M N := V.obj (U.obj M N)
 stateEmbedding M N := (V.stateEmbedding _).trans (U.stateEmbedding M N)
 filtered i j := V.filtered (U.filtered i j)
 preserves_mul f g k r a b c d w y i j := (V.preserves_mul (U.lift _ _ _ _ k r) (U.lift _ _ _ _ f g) _ _ (U.filtered i j) (U.filtered w y)).trans (congrArg V.restrictMatrix (U.preserves_mul f g k r a b c d w y i j))

def disjointUnion (A B C D : Type) [Fintype A][Fintype C][Finite B][Finite D] :
    TensorOperation A B C D (A⊕C) (B⊕D) where
 obj := union
 stateEmbedding M N := (Matching.unionEquiv M N _).symm.toEmbedding
 filtered := Matching.tensor_filtered
 preserves_mul f g k r _a _b _c _d _ _ _ _ := tensor_comp f g k r

end TensorOperation
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes

open Matching GradedSum Equiv Fintype Function Classical
open scoped BigOperators Matrix
noncomputable section
variable {A B : Type} [Fintype A][Finite B]
namespace GradedSum

def singleton (s : Matching A B) (h q : ℤ) : GradedSum A B :=
 { Vertex := Unit, resolution := fun _ => s, h := fun _ => h, q := fun _ => q }

end GradedSum
namespace ChainComplex

def zeroDifferential (L : GradedSum A B) : ChainComplex A B := ⟨L, 0, Submodule.zero_mem _, by simp⟩

def unshifted (s : Matching A B) : ChainComplex A B := zeroDifferential (singleton s 0 0)

def stateEquiv (s : Matching A B) : s.State ≃ (unshifted s).gradedSum.State :=
 { toFun x := ⟨(), x⟩, invFun x := x.snd, left_inv _ := rfl, right_inv _ := rfl }

variable {x y : Matching A B}

def singletonMap (f : x.StateMatrix y) : (unshifted x).Matrices (unshifted y) :=
  Matrix.of fun a b => f ((stateEquiv y).symm a) ((stateEquiv x).symm b)

lemma singletonMap_mem_hom (q) (f : x.StateMatrix y) (e : f ∈ Matching.filteredMaps x y q) :
    singletonMap f ∈ (unshifted x).Hom (unshifted y) 0 q :=
  (mem_hom_iff ..).mpr ⟨GradedSum.mem_filteredMaps_iff.mpr ⟨fun _ _ v => False.elim
        (v
          rfl), by intro _ _; change f ∈ Matching.filteredMaps x y (q+0-0); simpa⟩, by rw [homDifferential_apply]; change 0*_ - _ • (_*0) = _; rw (transparency := .default) [Matrix.zero_mul, Matrix.mul_zero]; simp⟩

lemma mem_unshifted_hom_iff (q) (f) :
    f ∈ (unshifted x).Hom (unshifted y) 0 q ↔ ∃ g ∈ Matching.filteredMaps x y q,
      f = singletonMap g := by
  constructor
  · intro v; set F := row (F := (unshifted x).gradedSum) f (show (unshifted y).gradedSum.Vertex from ()) (show (unshifted x).gradedSum.Vertex from ())
    change ∃ _, _ ∈ _ ∧ _
    refine ⟨F, ?_, ?_⟩
    · have i := (GradedSum.mem_filteredMaps_iff.mp (((mem_hom_iff ..).mp v).1)).filtered (show (unshifted y).gradedSum.Vertex from ()) (show (unshifted x).gradedSum.Vertex from ()); change F ∈ Matching.filteredMaps x y (q+0-0) at i; simp only [add_zero, sub_zero] at i;exact i
    ext ⟨_, i⟩ ⟨_, j⟩; rfl
  rintro ⟨g, u, rfl⟩; exact singletonMap_mem_hom q g u

lemma homotopic_iff_of_zero_d (m n : GradedSum A B) (f g) (h : ℤ) (q : ℤ) :
    (zeroDifferential m).Homotopic (zeroDifferential n) h q f g ↔ f = g := by
  constructor
  · rintro ⟨a, b, e⟩; rw [homDifferential_apply] at e; change f-g = 0*a-_ •(a*0) at e; rw (transparency := .default) [Matrix.zero_mul, Matrix.mul_zero] at e;apply sub_eq_zero.mp; simpa using e
  rintro rfl; exact Homotopic.refl _

def singletonEquiv (t : x.ColoringEquiv y) :
    GradedEquiv (unshifted x).gradedSum (unshifted y).gradedSum 0 0 where
 vertexEquiv := Equiv.refl Unit
 localEquiv _ := t
 degree _ := rfl
 quantumDegree _ := rfl

def singletonHomotopyEquiv (t : x.ColoringEquiv y) :
    HomotopyEquiv (unshifted x) (unshifted y) 0 0 :=
 (singletonEquiv t).homotopyEquiv ((mem_hom_iff ..).mpr ⟨(singletonEquiv t).forward_filtered, by rw [homDifferential_apply]; change 0*_ - _ • (_*0) = _; rw (transparency := .default) [Matrix.zero_mul, Matrix.mul_zero]; simp⟩)

end ChainComplex
end

end OAI.Geometry.Skein.Lee.Complexes
