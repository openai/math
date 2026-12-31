module

import Mathlib.Data.Matrix.ColumnRowPartitioned
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Action.Tensor

/-!
# Extensions in the monodromy argument

For a framed extension (block triangular cocycle), assuming the
conclusion already for subobject and quotient, prove it for the whole.
Split the extension over the local field (elementary since it's framed),
then use the fundamental sequence to represent it integrally (hence
over constants). Use BK to split it over `S`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open Matrix Filter
open scoped Kronecker

variable {K G : Type} [Field K] {P : Pair K}

namespace Action

variable {D : Action P G} {g : G}
variable {i j : Type} [Fintype i] [Fintype j]
variable {c : G → Matrix i i K} {d : G → Matrix j j K}
variable {b : G → Matrix i j K}

def tri (c : G → Matrix i i K) (d : G → Matrix j j K) (b : G → Matrix i j K)
    (g : G) : Matrix (i ⊕ j) (i ⊕ j) K :=
  fromBlocks (c g) (b g) 0 (d g)

omit [Fintype i] [Fintype j] in
theorem tri_lives {R : Subring K} :
    Lives R (tri c d b g) ↔ Lives R (c g) ∧ Lives R (d g) ∧ Lives R (b g) :=
  ⟨fun h => ⟨fun s t => h (.inl s) (.inl t),
    fun s t => h (.inr s) (.inr t), fun s t => h (.inl s) (.inr t)⟩,
    fun h => h.1.blocks h.2.2 .zero h.2.1⟩

variable [DecidableEq i] [DecidableEq j]

/-- Framed implies exactness of extension class in local field. -/
theorem Framed.split (hf : D.Framed (tri c d b)) :
    D.Framed c ∧ D.Framed d ∧ ∃ z, b = D.boundary c d z := by
  have incl (g) : D.Arrow g c (tri c d b) (fromRows 1 0) := by
    rw [Arrow, tri, fromRows_mul, fromRows_map, map_one_mat, map_zero_mat, fromBlocks_mul_fromRows]
    simp
  have proj (g) : D.Arrow g (tri c d b) d (fromCols 0 1) := by
    rw [Arrow, tri, fromCols_mul_fromBlocks, fromCols_map, map_one_mat, map_zero_mat, mul_fromCols]
    simp
  obtain ⟨fc,W,hw,h⟩ := hf.sub (Y := fromCols 1 0)
    (by rw [fromCols_mul_fromRows]; simp) incl
  refine ⟨fc, hf.quotient (Y := fromRows 0 1)
    (by rw [fromCols_mul_fromRows]; simp) proj, W.toCols₂, ?_⟩
  rw [← fromCols_toCols W, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hw
  funext g
  have e := (h g).eq
  rw [← fromCols_toCols W, hw, tri, fromCols_mul_fromBlocks, fromCols_map, mul_fromCols] at e
  rw [boundary, eq_sub_iff_add_eq, ← Matrix.one_mul (b g)]
  exact (fromCols_inj e).2

theorem shave {R} {z : Matrix i j K} (hz : Lives R z) :
    D.Iso R (tri c d b) (tri c d (b - D.boundary c d z)) := by
  refine ⟨fromBlocks 1 z 0 1, fromBlocks 1 (-z) 0 1,
    .blocks .one hz .zero .one, .blocks .one hz.neg .zero .one, ?_, ?_, ?_⟩
  · simp [fromBlocks_multiply, fromBlocks_one]
  · simp [fromBlocks_multiply, fromBlocks_one]
  · intro g
    rw [Arrow, tri, tri, fromBlocks_map, map_one_mat, map_one_mat, map_zero_mat,
      fromBlocks_multiply, fromBlocks_multiply, Pi.sub_apply, boundary]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    congr 1
    abel

omit [DecidableEq i] [DecidableEq j] in
theorem boundary_sub (z y : Matrix i j K) :
    D.boundary c d (z-y) = D.boundary c d z - D.boundary c d y := by
  funext g
  have : (z-y).map (D.σ g) = z.map (D.σ g) - y.map (D.σ g) :=
    Matrix.ext fun a b => map_sub (D.σ g) (z a b) (y a b)
  rw [Pi.sub_apply, boundary, this, Matrix.mul_sub, Matrix.sub_mul, sub_sub_sub_comm]
  rfl

theorem potential_sum (pc : D.Potential c) (pd : D.Potential d) :
    D.Potential (tri c d 0) := by
  obtain ⟨k, _, _, x,y,hx,hy,u,h⟩ := pc
  obtain ⟨l, _, _, a,b,ha,hb,v,h'⟩ := pd
  refine ⟨k ⊕ l, inferInstance, inferInstance, _, _, hx.block ha, hy.block hb, ?_,
    (h.and h').mono fun g hh => ⟨.of_period ?_, .of_frame ?_⟩⟩
  · rw [block_mul, u, v, block_one]
  · rw [show tri c d 0 g = block (c g) (d g) from rfl]
    rw [block_map, block_mul, hh.1.1.period, hh.2.1.period]
  · rw [show tri c d 0 g = block (c g) (d g) from rfl]
    rw [block_map, block_mul, hh.1.2.frame, hh.2.2.frame]

theorem solved_constants (L : D.Laws) (hf : D.Framed (tri c d b))
    (ha : ∀ g, Lives (P.A ⊓ P.O) (tri c d b g))
    (pc : D.Potential c) (pd : D.Potential d) :
    D.Solved (tri c d b) := by
  refine ⟨model ha, ?_⟩
  obtain ⟨fc,fd,z,rfl⟩ := hf.split
  simp only [tri_lives] at ha
  obtain ⟨w,hw,e⟩ := L.hom (fun g => (ha g).1) fc pc (fun g => (ha g).2.1) fd pd z
    (fun g => (ha g).2.2)
  have h := shave (c := c) (d := d) (b := D.boundary c d z) (D := D) hw
  rw [e, sub_self] at h
  exact (potential_sum pc pd).transport h.symm

theorem solved_models (L : D.Laws) (hf : D.Framed (tri c d b))
    (ha : ∀ g, Lives P.A (tri c d b g))
    (hc : ∀ g, Lives P.O (c g)) (hd : ∀ g, Lives P.O (d g))
    (pc : D.Potential c) (pd : D.Potential d) :
    D.Solved (tri c d b) := by
  obtain ⟨-, -, z,rfl⟩ := hf.split
  have : ∃ y, Lives P.A y ∧ Lives P.O (z-y) := by
    choose y hy hy' using fun i j => P.fundamental (z i j)
    exact ⟨Matrix.of y, hy, hy'⟩
  obtain ⟨y,hy,hi⟩ := this
  have h := shave (c := c) (d := d) (b := D.boundary c d z) (D := D) hy
  rw [← boundary_sub] at h
  refine (solved_constants L (hf.transport h) (fun g => ?_) pc pd).transport h.symm
  exact (h.affine ha g).inf (tri_lives.mpr ⟨hc g, hd g,
    ((hc g).mul (hi.map (D.map_int g))).sub (hi.mul (hd g))⟩)

theorem tri_iso {k l : Type} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]
    {e : G → Matrix k k K} {f : G → Matrix l l K}
    (hc : D.Iso P.A c e) (hd : D.Iso P.A d f) (b : G → Matrix i j K) :
    ∃ b', D.Iso P.A (tri c d b) (tri e f b') := by
  obtain ⟨x,y,hx,hy,u,v,h⟩ := hc
  obtain ⟨X,Y,hX,hY,U,V,H⟩ := hd
  refine ⟨fun g => x * b g * Y.map (D.σ g), _, _, hx.block hX, hy.block hY, ?_, ?_, ?_⟩
  · rw [block_mul, u, U, block_one]
  · rw [block_mul, v, V, block_one]
  · intro g
    rw [Arrow, tri, tri, block_map]
    simp only [block, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
    rw [(h g).eq, (H g).eq, Matrix.mul_assoc (x * _), ← Matrix.map_mul,
      V, map_one_mat, Matrix.mul_one]

theorem solved_tri (L : D.Laws) (hf : D.Framed (tri c d b))
    (ha : ∀ g, Lives P.A (tri c d b g)) (hc : D.Solved c) (hd : D.Solved d) :
    D.Solved (tri c d b) := by
  obtain ⟨k, _, _, e, h, he⟩ := hc.model
  obtain ⟨l, _, _, f, h', hf'⟩ := hd.model
  obtain ⟨_, H⟩ := tri_iso h h' b
  exact (solved_models L (hf.transport H) (H.affine ha)
    (fun g => (he g).right) (fun g => (hf' g).right)
    (hc.transport h).potential (hd.transport h').potential).transport H.symm

end Action
end OAI.ArithmeticGeometry.Langlands.PeriodRR
