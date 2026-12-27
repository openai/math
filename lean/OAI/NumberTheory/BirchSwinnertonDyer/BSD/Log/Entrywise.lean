module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relabel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-!
# Coefficientwise comparisons

A relation for reasoning about changes of coefficients in formulas
involving raw morphisms. Shapes are required to agree, as needed for
comparing specific labelings of products, not just objects up to isomorphism.

`Raw.Sent φ f f'` only compares the two arrow matrices; it need not imply
compatibility of the source or target objects. To compare objects, use
`Sent` on identities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Log

variable {R R' : Type*} [Ring R] [Ring R']
variable {φ : R →+* R'}
variable {m n m' n' : Shape}

structure Entrywise (φ : R →+* R') (a : Matrix m n R) (a' : Matrix m' n' R') : Prop where
  row : m = m'
  col : n = n'
  heq : a.map φ ≍ a'

namespace Entrywise

variable {a b : Matrix m n R} {a' b' : Matrix m' n' R'}

theorem graph (φ : R →+* R') (a : Matrix m n R) : Entrywise φ a (a.map φ) :=
  ⟨rfl,rfl,.refl _⟩

theorem eq {a' : Matrix m n R'} (h : Entrywise φ a a') : a.map φ = a' :=
  eq_of_heq h.heq

theorem unique (ha : Entrywise φ a a') (hb : Entrywise φ b b') (e : a = b) : a' = b' := by
  subst b
  exact eq_of_heq (ha.heq.symm.trans hb.heq)

theorem mul {k k' : Shape} {b : Matrix n k R} {b' : Matrix n' k' R'}
    (ha : Entrywise φ a a') (hb : Entrywise φ b b') :
    Entrywise φ (a*b) (a'*b') := by
  cases ha.row; cases ha.col; cases hb.col
  refine ⟨rfl,rfl,heq_of_eq ?_⟩
  rw [Matrix.map_mul, ha.eq, hb.eq]

theorem one (φ : R →+* R') (m : Shape) :
    Entrywise φ (1 : Matrix m m R) (1 : Matrix m m R') := by
  refine ⟨rfl,rfl,heq_of_eq ?_⟩
  ext i j
  simp [Matrix.one_apply]

theorem over {S : Subring R} {S' : Subring R'} (ha : Entrywise φ a a')
    (hs : ∀ x ∈ S, φ x ∈ S') (h : ∀ i j, a i j ∈ S) :
    ∀ i j, a' i j ∈ S' := by
  cases ha.row; cases ha.col
  rw [←ha.eq]
  exact fun i j => hs _ (h i j)

theorem reCol {k k' : Shape} (ha : Entrywise φ a a')
    (r : k ≃ n) (r' : k' ≃ n') (hk : k = k') (hr : r ≍ r') :
    Entrywise φ (Matrix.of (fun i j => a i (r j))) (Matrix.of (fun i j => a' i (r' j))) := by
  cases ha.row; cases ha.col; cases hk; cases hr
  rw [← ha.eq]
  exact graph ..


def kronMatrix {k l : Shape} (a : Matrix m n R) (b : Matrix k l R) :
    Matrix (m*k : Shape) (n*l : Shape) R :=
  Matrix.of (fun i j => a i.1 j.1 * b i.2 j.2)

theorem kron {k l k' l' : Shape} {b : Matrix k l R} {b' : Matrix k' l' R'}
    (ha : Entrywise φ a a') (hb : Entrywise φ b b') :
    Entrywise φ (kronMatrix a b) (kronMatrix a' b') := by
  cases ha.row; cases ha.col; cases hb.row; cases hb.col
  rw [←ha.eq, ←hb.eq]
  refine ⟨rfl,rfl,heq_of_eq ?_⟩
  ext i j
  exact map_mul φ (a i.1 j.1) (b i.2 j.2)

@[instance_reducible]
def mapCast (φ : R →+* R') (hm : m = m') (hn : n = n') (a : Matrix m n R) :
    Matrix m' n' R' :=
  cast (congrArg₂ (fun i j : Shape => Matrix i j R') hm hn) (a.map φ)

theorem ofMapCast (φ : R →+* R') (hm : m = m') (hn : n = n') (a : Matrix m n R) :
    Entrywise φ a (mapCast φ hm hn a) := by
  cases hm; cases hn; exact graph ..

end Entrywise


namespace Raw

open Proj
variable {X Y Z : Raw R} {X' Y' Z' : Raw R'}

@[instance_reducible]
def Sent (φ : R →+* R') (f : X ⟶ Y) (f' : X' ⟶ Y') : Prop :=
  Entrywise φ f.matrix f'.matrix

namespace Sent

variable {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

theorem matrix (h : Sent φ f f') : Entrywise φ f.matrix f'.matrix := h

theorem over {S : Subring R} {S' : Subring R'} (hf : Sent φ f f')
    (hs : ∀ x ∈ S, φ x ∈ S') (h : f.over S) : f'.over S' :=
  hf.matrix.over hs h

theorem unique (hf : Sent φ f f') (hg : Sent φ g g') (e : f = g) : f' = g' :=
  Hom.ext_matrix (hf.matrix.unique hg.matrix (congrArg _ e))

theorem graph (φ : R →+* R') (f : X ⟶ Y) :
    Sent φ f ((baseChange φ).map f) :=
  Entrywise.graph ..

theorem obj (φ : R →+* R') (X : Raw R) :
    Sent φ (𝟙 X) (𝟙 ((baseChange φ).obj X)) :=
  graph φ (𝟙 X)

theorem comp {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (hf : Sent φ f f') (hg : Sent φ g g') : Sent φ (f ≫ g) (f' ≫ g') :=
  hg.matrix.mul hf.matrix

variable (hx : Sent φ (𝟙 X) (𝟙 X')) (hy : Sent φ (𝟙 Y) (𝟙 Y'))

include hx hy

/-- Strict transport: if shapes definitionally agree, the underlying
matrix is definitionally the original matrix mapped. -/
@[instance_reducible]
def castMap (f : X ⟶ Y) : X' ⟶ Y' :=
  have h := Entrywise.ofMapCast φ hy.matrix.row hx.matrix.col f.matrix
  Raw.hom _ ((h.mul hx.matrix).unique h f.right_matrix)
    ((hy.matrix.mul h).unique h f.left_matrix)

theorem ofCastMap (f : X ⟶ Y) : Sent φ f (castMap hx hy f) :=
  Entrywise.ofMapCast φ hy.matrix.row hx.matrix.col f.matrix

theorem relabel (r : Relabel X Y) (r' : Relabel X' Y') (hr : r.e () ≍ r'.e ()) :
    Sent φ r.hom r'.hom :=
  hy.matrix.reCol (r.e ()) (r'.e ()) hx.matrix.col hr

theorem iso {f : X ⟶ Y} [IsIso f] (hf : Sent φ f f') : IsIso f' :=
  ⟨castMap hy hx (inv f),
    (hf.comp (ofCastMap ..)).unique hx (IsIso.hom_inv_id f),
    ((ofCastMap ..).comp hf).unique hy (IsIso.inv_hom_id f)⟩

theorem inv_sent [IsIso f] [IsIso f'] (hf : Sent φ f f') :
    Sent φ (inv f) (inv f') := by
  have g := ofCastMap hy hx (inv f)
  rwa [IsIso.eq_inv_of_hom_inv_id ((hf.comp g).unique hx (IsIso.hom_inv_id f))] at g

end Sent
end Raw

namespace RawOver

open Proj
variable {S T U : Subring R} {S' T' U' : Subring R'}
variable {X Y Z : RawOver S} {X' Y' Z' : RawOver S'}

@[instance_reducible]
def Sent (φ : R →+* R') (f : X ⟶ Y) (f' : X' ⟶ Y') : Prop :=
  Raw.Sent φ f.raw f'.raw

namespace Sent

variable {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

theorem raw (h : Sent φ f f') : Raw.Sent φ f.raw f'.raw := h

theorem unique (hf : Sent φ f f') (hg : Sent φ g g') (e : f = g) : f' = g' :=
  Hom.raw_ext (hf.raw.unique hg.raw (congrArg _ e))

theorem graph (φ : R →+* R') (hs : ∀ x ∈ S, φ x ∈ S') (f : X ⟶ Y) :
    Sent φ f ((baseChange φ hs).map f) :=
  Raw.Sent.graph φ f.raw

theorem obj (φ : R →+* R') (hs : ∀ x ∈ S, φ x ∈ S') (X : RawOver S) :
    Sent φ (𝟙 X) (𝟙 ((baseChange φ hs).obj X)) :=
  graph φ hs (𝟙 X)

theorem comp {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (hf : Sent φ f f') (hg : Sent φ g g') : Sent φ (f ≫ g) (f' ≫ g') :=
  hf.raw.comp hg.raw

theorem enlarge (hf : Sent φ f f') (h : S ≤ T) (h' : S' ≤ T') :
    Sent φ ((enlarge h).map f) ((enlarge h').map f') :=
  hf

theorem enlarge_obj (hf : Sent φ (𝟙 X) (𝟙 X')) (h : S ≤ T) (h' : S' ≤ T') :
    Sent φ (𝟙 ((RawOver.enlarge h).obj X)) (𝟙 ((RawOver.enlarge h').obj X')) :=
  hf

theorem relabel (hx : Sent φ (𝟙 X) (𝟙 X')) (hy : Sent φ (𝟙 Y) (𝟙 Y'))
    (r : Relabel X Y) (r' : Relabel X' Y') (hr : r.e () ≍ r'.e ()) :
    Sent φ r.hom r'.hom :=
  hy.raw.matrix.reCol (r.e ()) (r'.e ()) hx.raw.matrix.col hr

theorem one (φ : R →+* R') (S : Subring R) (S' : Subring R') :
    Sent φ (𝟙 (one (ctrl S))) (𝟙 (one (ctrl S'))) :=
  Entrywise.one φ 1

variable (K : Kronecker (ctrl S) (ctrl T) (ctrl U))
variable (L : Kronecker (ctrl S') (ctrl T') (ctrl U'))
variable {V W : RawOver T} {V' W' : RawOver T'}

theorem kron {g : V ⟶ W} {g' : V' ⟶ W'} (hf : Sent φ f f') (hg : Sent φ g g') :
    Sent φ (K.map f g) (L.map f' g') :=
  hf.raw.matrix.kron hg.raw.matrix

theorem kron_obj (hf : Sent φ (𝟙 X) (𝟙 X')) (hg : Sent φ (𝟙 V) (𝟙 V')) :
    Sent φ (𝟙 (K.obj X V)) (𝟙 (L.obj X' V')) := by
  rw [← K.map_id, ← L.map_id]
  exact kron K L hf hg

end Sent
end RawOver
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
