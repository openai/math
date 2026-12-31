module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Linear
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Pair.Order
public import Mathlib.Order.Filter.Basic

/-!
# Matrix formalism for the monodromy argument

A "cocycle" here can be any family `c` of square matrices, describing the
semilinear action `x ↦ c g • σ_g(x)` of an element `g`. (In our application
`G` is a group and the action property will follow from triviality in some
basis; no need to assume it.) We track changes of basis, possibly also
changing the indexing type. Our ambient ring is the field `K`
(in application `BdR`), but we also track matrices living over `A`
(the affine ring), `O` (the local DVR), `S` (playing `BSt`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open Matrix Filter
open scoped Kronecker

variable {K G : Type} [Field K] {P : Pair K}

structure Action (P : Pair K) (G : Type) where
  σ : G → (K →+* K)
  map_int : ∀ g, ∀ ⦃x⦄, x ∈ P.O → σ g x ∈ P.O
  map_aff : ∀ g, ∀ ⦃x⦄, x ∈ P.A → σ g x ∈ P.A
  map_t : ∀ (g) (d : ℤ), P.t ^ d / σ g (P.t ^ d) ∈ P.O
  S : Subring K
  le : P.A ≤ S
  /-- For potential assertions (after restriction). -/
  small : Filter G

namespace Action

variable (D : Action P G)
variable {i j k : Type} [Fintype i] [Fintype j] [Fintype k]

section

variable (c : G → Matrix i i K) (d : G → Matrix j j K)

/-- Equivariance of the linear map `X` from `c` to `d`, at `g`. -/
def Arrow (g : G) (c : G → Matrix i i K) (d : G → Matrix j j K) (X : Matrix j i K) : Prop :=
  X * c g = d g * X.map (D.σ g)

variable [DecidableEq i] [DecidableEq j]

/-- Change of basis over `R`. -/
def Iso (R : Subring K) (c : G → Matrix i i K) (d : G → Matrix j j K) : Prop :=
  ∃ (X : Matrix j i K) (Y : Matrix i j K), Lives R X ∧ Lives R Y ∧ X * Y = 1 ∧ Y * X = 1 ∧ ∀ g, D.Arrow g c d X

/-- Trivializable over the local field. -/
def Framed : Prop := ∃ T, UnitMat T ∧ ∀ g, D.Arrow g c 1 T

/-- After restriction, a retract of a trivial cocycle over `S`. -/
def Potential : Prop :=
  ∃ (j : Type) (_ : Fintype j) (_ : DecidableEq j)
    (X : Matrix i j K) (Y : Matrix j i K),
    Lives D.S X ∧ Lives D.S Y ∧ X * Y = 1 ∧
    ∀ᶠ g in D.small, D.Arrow g 1 c X ∧ D.Arrow g c 1 Y

/-- Affine change of basis into a constants-valued cocycle. -/
def Model : Prop :=
  ∃ (j : Type) (_ : Fintype j) (_ : DecidableEq j)
    (d : G → Matrix j j K), D.Iso P.A c d ∧ ∀ g, Lives (P.A ⊓ P.O) (d g)

/-- Conclusion for our induction on cocycles. -/
structure Solved : Prop where
  model : D.Model c
  potential : D.Potential c

end

/-- Inputs to the monodromy argument besides `Extension P`. -/
structure Laws : Prop where
  standard : ∀ (n : ℕ) (_ : NeZero n) (d : ℤ), ∃ M : Matrix (Fin n) (Fin n) K,
    GoodMat D.S M ∧ P.Order M.det d ∧
    (∀ g, Lives P.A (M⁻¹ * M.map (D.σ g))) ∧
    ∀ R : Subalgebra K (Matrix (Fin n) (Fin n) K),
      (∀ X, Lives P.A X → Lives P.O (M * X * M⁻¹) → X ∈ R) → ∀ X, X ∈ R
  sen {i : Type} [Fintype i] [DecidableEq i] {c : G → Matrix i i K}
    (h : ∀ g, Lives (P.A ⊓ P.O) (c g)) {T} (ht : GoodMat P.O T)
    (ht' : ∀ g, D.Arrow g c 1 T) : D.Potential c
  bk {i : Type} [Fintype i] [DecidableEq i] {c : G → Matrix i i K}
    (h : ∀ g, Lives (P.A ⊓ P.O) (c g)) (hf : D.Framed c) (hp : D.Potential c)
    (z : i → K) (hz : ∀ g k, (c g *ᵥ (D.σ g ∘ z) - z) k ∈ P.A ⊓ P.O) :
    ∃ w, (∀ k, w k ∈ D.S) ∧
      ∀ g, c g *ᵥ (D.σ g ∘ w) - w = c g *ᵥ (D.σ g ∘ z) - z

variable {D}
variable {c : G → Matrix i i K} {d : G → Matrix j j K} {e : G → Matrix k k K}
variable {g : G}

namespace Arrow

variable {X : Matrix j i K} {Y : Matrix i j K}

theorem eq (h : D.Arrow g c d X) :
    X * c g = d g * X.map (D.σ g) := h

theorem frame [DecidableEq j] (h : D.Arrow g c 1 X) :
    X * c g = X.map (D.σ g) := by rw [h.eq, Pi.one_apply, Matrix.one_mul]

theorem of_frame [DecidableEq j] (h : X * c g = X.map (D.σ g)) :
    D.Arrow g c 1 X := by rwa [Arrow, Pi.one_apply, Matrix.one_mul]

theorem period [DecidableEq i] (h : D.Arrow g 1 d X) :
    d g * X.map (D.σ g) = X := by rw [← h.eq, Pi.one_apply, Matrix.mul_one]

theorem of_period [DecidableEq i] (h : d g * X.map (D.σ g) = X) :
    D.Arrow g 1 d X := by rw [Arrow, Pi.one_apply, Matrix.mul_one, h]

theorem triv [DecidableEq i] [DecidableEq j] (h : X.map (D.σ g) = X) :
    D.Arrow g 1 1 X :=
  .of_frame (by rw [Pi.one_apply, Matrix.mul_one, h])

theorem comp {Z : Matrix k j K} (hz : D.Arrow g d e Z) (hx : D.Arrow g c d X) :
    D.Arrow g c e (Z * X) := by
  rw [Arrow, Matrix.mul_assoc, hx.eq, ← Matrix.mul_assoc, hz.eq,
    Matrix.map_mul, Matrix.mul_assoc]

variable [DecidableEq i] [DecidableEq j]

theorem id : D.Arrow g c c 1 := by
  rw [Arrow, map_one_mat, Matrix.mul_one, Matrix.one_mul]

theorem symm (h : D.Arrow g c d X) (hxy : X * Y = 1) (hyx : Y * X = 1) :
    D.Arrow g d c Y := by
  calc
    Y * d g = Y * d g * (X.map (D.σ g) * Y.map (D.σ g)) := by
      rw [← Matrix.map_mul, hxy, map_one_mat, Matrix.mul_one]
    _ = c g * Y.map (D.σ g) := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc Y, ← h.eq, ← Matrix.mul_assoc Y, hyx, Matrix.one_mul]

theorem inv {d : G → Matrix i i K} {X : Matrix i i K}
    (h : D.Arrow g c d X) (hx : UnitMat X) :
    D.Arrow g d c X⁻¹ :=
  h.symm hx.mul_inv hx.inv_mul

end Arrow

variable [DecidableEq i] [DecidableEq j] [DecidableEq k]
variable {R : Subring K}

namespace Iso

theorem refl : D.Iso R c c :=
  ⟨1, 1, .one, .one, one_mul _, one_mul _, fun _ => .id⟩

theorem good {d : G → Matrix i i K} {X : Matrix i i K} (h : GoodMat R X)
    (hx : ∀ g, D.Arrow g c d X) : D.Iso R c d :=
  ⟨_, _, h.lives, h.lives_inv, h.unit.mul_inv, h.unit.inv_mul, hx⟩

theorem symm (h : D.Iso R c d) : D.Iso R d c := by
  obtain ⟨x,y,hx,hy,u,v,h⟩ := h
  exact ⟨_,_,hy,hx,v,u,fun g => (h g).symm u v⟩

theorem mono (h : D.Iso R c d) {S} (hle : R ≤ S) : D.Iso S c d := by
  obtain ⟨x,y,hx,hy,u,v,h⟩ := h
  exact ⟨_,_,hx.mono hle,hy.mono hle,u,v,h⟩

theorem trans (h : D.Iso R c d) (h' : D.Iso R d e) : D.Iso R c e := by
  obtain ⟨x,y,hx,hy,u,v,h⟩ := h
  obtain ⟨a,b,ha,hb,s,t,h'⟩ := h'
  refine ⟨_,_,ha.mul hx,hy.mul hb,?_,?_,fun g => (h' g).comp (h g)⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc a, u, Matrix.mul_one, s]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc y, t, Matrix.mul_one, v]

theorem affine (h : D.Iso P.A c d) (hc : ∀ g, Lives P.A (c g)) :
    ∀ g, Lives P.A (d g) := by
  obtain ⟨x,y,hx,hy,u,-,h⟩ := h
  intro g
  have := (hx.mul (hc g)).mul (hy.map (D.map_aff g))
  rwa [(h g).eq, Matrix.mul_assoc, ← Matrix.map_mul, u, map_one_mat, Matrix.mul_one] at this

end Iso

namespace Framed

theorem unit (hf : D.Framed c) (g) : UnitMat (c g) := by
  obtain ⟨T,ht,h⟩ := hf
  rw [← ht.inv_mul_left (c g), (h g).frame]
  exact ht.inv.mul (ht.map _)

/-- Extract a frame (and an equivariant left inverse) for a subobject:
choose independent rows in a trivialization. -/
theorem sub (hf : D.Framed d) {X : Matrix j i K} {Y}
    (hy : (Y : Matrix i j K) * X = 1) (hx : ∀ g, D.Arrow g c d X) :
    D.Framed c ∧ ∃ Z : Matrix i j K, Z * X = 1 ∧ ∀ g, D.Arrow g d c Z := by
  obtain ⟨T,ht,h⟩ := hf
  obtain ⟨f,hf⟩ := minor_rows (show Y * T⁻¹ * (T * X) = 1 from by
    rw [Matrix.mul_assoc, ht.inv_mul_left, hy])
  let S := T.submatrix f id
  have u : UnitMat (S * X) := hf
  have hs (g) : D.Arrow g d 1 S :=
    .of_frame (congrArg (fun A => A.submatrix f id) (h g).frame)
  have h' (g) := (hs g).comp (hx g)
  exact ⟨⟨_,u,h'⟩, (S * X)⁻¹ * S, by rw [Matrix.mul_assoc, u.inv_mul],
    fun g => ((h' g).inv u).comp (hs g)⟩

/-- A spanning set of invariant vectors implies existence of frame. -/
theorem of_periods {X : Matrix i j K} {Y : Matrix j i K}
    (hy : X * Y = 1) (hx : ∀ g, D.Arrow g 1 c X) : D.Framed c := by
  obtain ⟨f,hf⟩ := minor_cols hy
  have h (g) : D.Arrow g 1 c (X.submatrix id f) :=
    .of_period (congrArg (fun A => A.submatrix id f) (hx g).period)
  exact ⟨_,hf.inv,fun g => (h g).inv hf⟩

theorem quotient (hf : D.Framed c) {X : Matrix j i K} {Y : Matrix i j K}
    (hy : X * Y = 1) (hx : ∀ g, D.Arrow g c d X) : D.Framed d := by
  obtain ⟨T,ht,h⟩ := hf
  exact of_periods (show X * T⁻¹ * (T * Y) = 1 from by
    rw [Matrix.mul_assoc, ht.inv_mul_left, hy]) (fun g => (hx g).comp ((h g).inv ht))

theorem transport (hf : D.Framed c) (h : D.Iso R c d) : D.Framed d := by
  obtain ⟨_,_,_,_,u,_,hx⟩ := h
  exact hf.quotient u hx

end Framed

namespace Potential

theorem retract (hp : D.Potential c) {X : Matrix j i K} {Y : Matrix i j K}
    (hx : Lives D.S X) (hy : Lives D.S Y) (u : X * Y = 1)
    (h1 : ∀ g, D.Arrow g c d X) (h2 : ∀ g, D.Arrow g d c Y) :
    D.Potential d := by
  obtain ⟨k, _, _, a,b,ha,hb,v,h⟩ := hp
  refine ⟨k, inferInstance, inferInstance, _, _, hx.mul ha, hb.mul hy, ?_, h.mono ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc X, v, Matrix.mul_one, u]
  · exact fun g hg => ⟨(h1 g).comp hg.1, hg.2.comp (h2 g)⟩

theorem transport (hp : D.Potential c) (h : D.Iso D.S c d) : D.Potential d := by
  obtain ⟨_,_,hx,hy,u,v,h⟩ := h
  exact hp.retract hx hy u h (fun g => (h g).symm u v)

theorem of_frame {T} (hu : GoodMat D.S T)
    (h : ∀ᶠ g in D.small, D.Arrow g c 1 T) :
    D.Potential c :=
  ⟨i, inferInstance, inferInstance, _, _, hu.lives_inv, hu.lives, hu.unit.inv_mul,
    h.mono fun _ hg => ⟨hg.inv hu.unit, hg⟩⟩

end Potential

theorem Solved.transport (hc : D.Solved c) (h : D.Iso P.A c d) : D.Solved d := by
  obtain ⟨k, _, _, e, he, hr⟩ := hc.model
  exact ⟨⟨k, inferInstance, inferInstance, e, h.symm.trans he, hr⟩,
    hc.potential.transport (h.mono D.le)⟩

theorem model_of (h : D.Iso P.A c d) (h' : ∀ g, Lives (P.A ⊓ P.O) (d g)) : D.Model c :=
  ⟨j, inferInstance, inferInstance, d, h, h'⟩

theorem model (h : ∀ g, Lives (P.A ⊓ P.O) (c g)) : D.Model c :=
  model_of .refl h

/-- Change cocycle by rectangular basis matrices. -/
def change (D : Action P G) (c : G → Matrix i i K) (X : Matrix i j K) (Y : Matrix j i K)
    (g : G) : Matrix j j K :=
  Y * c g * X.map (D.σ g)

variable {X : Matrix i j K} {Y : Matrix j i K}

omit [DecidableEq j] in
theorem change_arrow (h : X * Y = 1) : D.Arrow g (D.change c X Y) c X := by
  rw [Arrow, change, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul]

theorem change_iso (hx : Lives R X) (hy : Lives R Y) (u : X * Y = 1) (v : Y * X = 1) :
    D.Iso R (D.change c X Y) c :=
  ⟨_,_,hx,hy,u,v,fun _ => change_arrow u⟩

theorem solved_empty [IsEmpty i] : D.Solved c := by
  refine ⟨model (fun _ i => isEmptyElim i),
    Potential.of_frame .one (Eventually.of_forall fun _ => ?_)⟩
  exact Matrix.ext fun i => isEmptyElim i

end Action
end OAI.ArithmeticGeometry.Langlands.PeriodRR
