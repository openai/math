module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ControlVector

/-!
# Vector coherence for knots

To verify equality of product maps, test on products of vectors. It suffices
to use specific projected columns (`dot`). Under tightness they read off
the coordinate isomorphism columns exactly. This doesn't need support
hypotheses. Intertwining products of general vectors with product maps does
need support conditions; we give a one-sided version.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log

variable {R : Type*} [Ring R] {X Y Z : Raw R}
open Proj

/-- Projected column. -/
def Proj.dot (X : Raw R) (i : X.shape) : Vec X := Raw.col (𝟙 X) i

theorem Proj.over.dot {S : Subring R} (hx : X.over S) (i) : (X.dot i).hom.over S :=
  fun _ _ => hx _ i

namespace Raw

@[simp] theorem col_ap (f : X ⟶ Y) (g : Y ⟶ Z) (i) :
    (col f i).ap g = col (f ≫ g) i := rfl

@[simp] theorem dot_ap (f : X ⟶ Y) (i) : (X.dot i).ap f = col f i := by
  simp [Proj.dot]

theorem col_ext {f g : X ⟶ Y} (e : ∀ i, col f i = col g i) : f = g :=
  Hom.ext_matrix (Matrix.ext fun j i => congrArg (fun v : Vec Y => v.hom.matrix j ()) (e i))

end Raw
namespace Knot

variable (K : Knot X Y Z)

def vec (v : Vec X) (w : Vec Y) : Vec Z :=
  Raw.col (grid v.hom w.hom ≫ K.hom) ((), ())


variable {S T U : Subring R}
variable {K}

theorem Over.vec (h : K.Over S) {v : Vec X} {w : Vec Y}
    (hv : v.hom.over S) (hw : w.hom.over S) : (K.vec v w).hom.over S :=
  fun _ _ => ((grid_over hv hw).comp h.hom) _ _

theorem Tight.vec_dot (h : K.Tight) (i j) :
    K.vec (X.dot i) (Y.dot j) = Raw.col K.hom (i,j) := by
  rw [vec]
  conv_rhs => rw [← h.grid_hom]
  rfl

theorem Label.vec_dot (l : K.Label) (i j) :
    K.vec (X.dot i) (Y.dot j) = Z.dot (l.e (i,j)) := by
  rw [l.tight.vec_dot]
  exact Vec.ext (Hom.ext_matrix (Matrix.ext fun z _ => l.hom ..))

theorem Tight.vec_ext (h : K.Tight) {L : Knot X Y Z} (h' : L.Tight)
    (e : ∀ i j, K.vec (X.dot i) (Y.dot j) = L.vec (X.dot i) (Y.dot j)) :
    K = L :=
  h.ext h' (Raw.col_ext (by rintro ⟨i,j⟩; rw [← h.vec_dot, ← h'.vec_dot, e]))

theorem Tight.detect (h : K.Tight) {Z' : Raw R} {f g : Z ⟶ Z'}
    (e : ∀ i j, (K.vec (X.dot i) (Y.dot j)).ap f = (K.vec (X.dot i) (Y.dot j)).ap g) :
    f = g := by
  have := h.epi_hom
  rw [← cancel_epi K.hom]
  apply Raw.col_ext
  rintro ⟨i,j⟩
  rw [← Raw.col_ap, ← Raw.col_ap, ← h.vec_dot,e]

variable {X' Y' Z' : Raw R}

theorem Tight.vec_map (h : K.Tight) (K' : Knot X' Y' Z')
    (hc : Cross S T U) (hx : X.over S) {v : Vec X} (hv : v.hom.over S) (w : Vec Y)
    (f : X ⟶ X') {g : Y ⟶ Y'} (hg : g.over T) :
    (K.vec v w).ap (K.map K' f g) = K'.vec (v.ap f) (w.ap g) := by
  rw [vec, Raw.col_ap, Category.assoc, h.hom_map K' hc hx _ hg, grid_comp_assoc _ _ hc hv hg]
  rfl

theorem Tight.eq_map (h : K.Tight) {K' : Knot X' Y' Z'}
    (hc : Cross S T U) (hx : X.over S)
    {f : X ⟶ X'} {g : Y ⟶ Y'} (hg : g.over T) {a : Z ⟶ Z'}
    (e : ∀ i j, (K.vec (X.dot i) (Y.dot j)).ap a =
      K'.vec ((X.dot i).ap f) ((Y.dot j).ap g)) :
    a = K.map K' f g :=
  h.detect (fun i j => (e i j).trans (h.vec_map _ hc hx (hx.dot _) _ _ hg).symm)

/-- Label criterion: vectors and projectors suffice. -/
def Tight.label (h : K.Tight)
    (e : (X.shape*Y.shape : Shape) ≃ Z.shape)
    (hp : ∀ p q, Z.proj (e p) (e q) = X.proj p.1 q.1 * Y.proj p.2 q.2)
    (hv : ∀ i j, K.vec (X.dot i) (Y.dot j) = Z.dot (e (i,j))) :
    K.Label := by
  have hom (z p) : K.hom.matrix z p = Z.proj z (e p) :=
    congrArg (fun v : Vec Z => v.hom.matrix z ()) ((h.vec_dot p.1 p.2).symm.trans (hv p.1 p.2))
  refine ⟨h,e,hom,fun p z => ?_⟩
  obtain ⟨q,rfl⟩ := e.surjective z
  have m : Z.dot (e q) = Raw.col K.hom q := (hv q.1 q.2).symm.trans (h.vec_dot ..)
  have m' := congrArg (Vec.ap K.inv) m
  rw [Raw.dot_ap, Raw.col_ap, h.hom_inv] at m'
  rw [hp]
  exact congrArg (fun v => v.hom.matrix p ()) m'

@[simp] theorem post_vec (K : Knot X Y Z) (f : Z ⟶ Z') (g : Z' ⟶ Z) (v w) :
    (K.post f g).vec v w = (K.vec v w).ap f := by simp [post,vec]

/-- Transport labels under the symmetry. -/
def Label.braid (l : K.Label) {L : Knot Y X Z} (h : L.Tight)
    (hc : Cross S T U) (hx : X.over S) (hy : Y.over T)
    (e : ∀ i j, K.vec (X.dot i) (Y.dot j) = L.vec (Y.dot j) (X.dot i)) : L.Label :=
  h.label ((Equiv.prodComm ..).trans l.e) (fun _ _ =>
    (l.proj ..).trans (hc.commute _ (hx ..) _ (hy ..)).eq)
    (fun j i => (e i j).symm.trans (l.vec_dot i j))

section Rotate
variable {A B C AB BC ABC : Raw R}
variable {L : Knot A B AB} {N : Knot AB C ABC}
variable {M : Knot B C BC} {P : Knot A BC ABC}

def Rotates (L : Knot A B AB) (M : Knot B C BC)
    (N : Knot AB C ABC) (P : Knot A BC ABC) : Prop :=
  ∀ i j k, N.vec (L.vec (A.dot i) (B.dot j)) (C.dot k) =
           P.vec (A.dot i) (M.vec (B.dot j) (C.dot k))

def Rotates.left (h : Rotates L M N P)
    (l : L.Label) (m : M.Label) (p : P.Label) (t : N.Tight) :
    N.Label := by
  let e := (l.e.symm.prodCongr (Equiv.refl C.shape)).trans <|
    (Equiv.prodAssoc ..).trans (((Equiv.refl A.shape).prodCongr m.e).trans p.e)
  have eqn i j k : e (l.e (i,j), k) = p.e (i, m.e (j,k)) := by
    simp [e]
    rfl
  refine t.label e ?_ ?_
  · rintro ⟨a,k⟩ ⟨a',k'⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := l.e.surjective a
    obtain ⟨⟨i',j'⟩,rfl⟩ := l.e.surjective a'
    erw [eqn, eqn, p.proj, m.proj, l.proj, mul_assoc]
  · intro a k
    obtain ⟨⟨i,j⟩,rfl⟩ := l.e.surjective a
    erw [← l.vec_dot, h, m.vec_dot, p.vec_dot, eqn]

def Rotates.right (h : Rotates L M N P)
    (l : L.Label) (m : M.Label) (n : N.Label) (t : P.Tight) :
    P.Label := by
  let e := ((Equiv.refl A.shape).prodCongr m.e.symm).trans <|
    (Equiv.prodAssoc ..).symm.trans ((l.e.prodCongr (Equiv.refl C.shape)).trans n.e)
  have eqn i j k : e (i, m.e (j,k)) = n.e (l.e (i,j), k) := by
    simp [e]
    rfl
  refine t.label e ?_ ?_
  · rintro ⟨i,b⟩ ⟨i',b'⟩
    obtain ⟨⟨j,k⟩,rfl⟩ := m.e.surjective b
    obtain ⟨⟨j',k'⟩,rfl⟩ := m.e.surjective b'
    erw [eqn, eqn, n.proj, l.proj, m.proj, mul_assoc]
  · intro i b
    obtain ⟨⟨j,k⟩,rfl⟩ := m.e.surjective b
    erw [← m.vec_dot, ← h, l.vec_dot, n.vec_dot, eqn]

end Rotate

section Push
variable {R' : Type*} [Ring R'] (φ : R →+* R')
local notation "F" => Raw.baseChange φ

@[instance_reducible] def push (K : Knot X Y Z) : Knot ((F).obj X) ((F).obj Y) ((F).obj Z) where
  hom := Raw.hom (K.hom.matrix.map φ) (Matrix.mul_one _)
    ((F).map K.hom).left_matrix
  inv := Raw.hom (K.inv.matrix.map φ) ((F).map K.inv).right_matrix (Matrix.one_mul _)

@[simp] theorem hom_push (K : Knot X Y Z) :
    (K.push φ).hom.matrix = K.hom.matrix.map φ := rfl

@[simp] theorem inv_push (K : Knot X Y Z) :
    (K.push φ).inv.matrix = K.inv.matrix.map φ := rfl

theorem push_mkron {m n k l : Shape} (A : Matrix m n R) (B : Matrix k l R) :
    (mkron A B).map φ = mkron (A.map φ) (B.map φ) :=
  Matrix.ext fun _ _ => map_mul φ _ _

theorem Tight.push (h : K.Tight) : (K.push φ).Tight where
  inv_hom := Hom.ext_matrix (by
    rw [Hom.matrix_comp, hom_push, inv_push, ← Matrix.map_mul,
      ← Hom.matrix_comp, h.inv_hom]
    rfl)
  hom_inv := Hom.ext_matrix (by
    rw [Hom.matrix_comp, hom_push, inv_push, ← Matrix.map_mul,
      ← Hom.matrix_comp, h.hom_inv, grid_matrix,push_mkron]
    rfl)

theorem Over.push (h : K.Over S) {S' : Subring R'} (m : ∀ x ∈ S, φ x ∈ S') :
    (K.push φ).Over S' :=
  ⟨fun i j => m _ (h.hom i j), fun i j => m _ (h.inv i j)⟩

theorem push_map (K : Knot X Y Z) (K' : Knot X' Y' Z')
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (F).map (K.map K' f g) = (K.push φ).map (K'.push φ) ((F).map f) ((F).map g) := by
  apply Hom.ext_matrix
  rw [Raw.matrix_baseChange, map_matrix, Matrix.map_mul, Matrix.map_mul, push_mkron]
  rfl

theorem push_vec (K : Knot X Y Z) (v w) :
    Vec.push F (K.vec v w) = (K.push φ).vec (Vec.push F v) (Vec.push F w) := by
  have eq : (K.hom.matrix * mkron v.hom.matrix w.hom.matrix).map φ = _ := Matrix.map_mul
  rw [push_mkron] at eq
  exact Vec.ext (Hom.ext_matrix (Matrix.ext fun i _ =>
    congrArg (· i ((),())) eq))

def Label.push (l : K.Label) : (K.push φ).Label :=
  ⟨l.tight.push φ, l.e, fun _ _ => congrArg φ (l.hom ..), fun _ _ => congrArg φ (l.inv ..)⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.push_dot (i) :
    Vec.push F (X.dot i) = ((F).obj X).dot i := rfl

theorem Rotates.push {A B C AB BC ABC : Raw R} {L : Knot A B AB} {N : Knot AB C ABC}
    {M : Knot B C BC} {P : Knot A BC ABC}
    (h : Rotates L M N P) :
    Rotates (L.push φ) (M.push φ) (N.push φ) (P.push φ) := by
  intro i j k
  rw [← Raw.push_dot, ← Raw.push_dot, ← Raw.push_dot]
  simp only [← push_vec, h i j k]

end Push

end Knot
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
