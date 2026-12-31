module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Slatted.Slats
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Integer joint masks on pieces: criterion

For TP lower bound. Elementary congruence manipulation, shared between
section and cochain levels of the construction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork

open Studio

section
variable {I J R M D : Type} [Ring R] [AddCommGroup M] [Module R M] [Sub D]

/-- Pairwise congruence: *on every cell*, the output reads as the given
integer multiple of the input. No requirement of membership in the numerator
`W d` (supplied separately). -/
def Sees (W : D → Submodule R M) (d : D) (a : I → D) (b : J → D)
    (k : I → J → ℤ) (x y : M) : Prop :=
  ∀ i j, y - k i j • x ∈ W (d - a i) ⊔ W (d - b j)

namespace Sees

variable {W : D → Submodule R M} {d : D} {a : I → D} {b : J → D}
    {k k' : I → J → ℤ} {x x' y y' z : M}

theorem zero : Sees W d a b k 0 0 := fun _ _ => by simp

theorem add (h : Sees W d a b k x y) (h' : Sees W d a b k x' y') :
    Sees W d a b k (x + x') (y + y') := by
  intro i j
  rw [smul_add, add_sub_add_comm]
  exact add_mem (h i j) (h' i j)

theorem sub (h : Sees W d a b k x y) (h' : Sees W d a b k x' y') :
    Sees W d a b k (x - x') (y - y') := by
  intro i j
  rw [smul_sub, sub_sub_sub_comm]
  exact sub_mem (h i j) (h' i j)

theorem addKey (h : Sees W d a b k x y) (h' : Sees W d a b k' x y') :
    Sees W d a b (fun i j => k i j + k' i j) x (y + y') := by
  intro i j
  rw [add_smul, add_sub_add_comm]
  exact add_mem (h i j) (h' i j)

theorem comp (h : Sees W d a b k y z) (h' : Sees W d a b k' x y) :
    Sees W d a b (fun i j => k i j * k' i j) x z := by
  intro i j
  simpa only [smul_sub, sub_add_sub_cancel, mul_smul] using
    add_mem (h i j) (zsmul_mem (h' i j) (k i j))

theorem swap (h : Sees W d a b k x y) :
    Sees W d b a (fun j i => k i j) x y := by
  intro j i
  rw [sup_comm]
  exact h i j

theorem of_left (f : I → ℤ) (h : ∀ i, y - f i • x ∈ W (d - a i)) :
    Sees W d a b (fun i _ => f i) x y :=
  fun i _ => Submodule.mem_sup_left (h i)

theorem const (c : ℤ) (x : M) :
    Sees W d a b (fun _ _ => c) x (c • x) := fun _ _ => by simp

theorem larger {e : D}
    (h : Sees W d a b k x y)
    (ha : ∀ i, W (d - a i) ≤ W (e - a i)) (hb : ∀ j, W (d - b j) ≤ W (e - b j)) :
    Sees W e a b k x y :=
  fun i j => sup_le_sup (ha i) (hb j) (h i j)

theorem smul (h : Sees W d a b k x y) (c : R) :
    Sees W d a b k (c • x) (c • y) := by
  intro i j
  rw [smul_comm, ← smul_sub]
  exact Submodule.smul_mem _ _ (h i j)

theorem zsmul (h : Sees W d a b k x y) (c : ℤ) :
    Sees W d a b k (c • x) (c • y) := by
  intro i j
  rw [smul_comm, ← smul_sub]
  exact zsmul_mem (h i j) _

theorem send {N : Type} [AddCommGroup N] [Module R N]
    {X : D → Submodule R N} {e : D}
    (h : Sees W d a b k x y) (f : M →ₗ[R] N)
    (ha : ∀ i, ∀ ⦃z⦄, z ∈ W (d - a i) → f z ∈ X (e - a i))
    (hb : ∀ j, ∀ ⦃z⦄, z ∈ W (d - b j) → f z ∈ X (e - b j)) :
    Sees X e a b k (f x) (f y) := by
  intro i j
  obtain ⟨_, hx, _, hy, e⟩ := Submodule.mem_sup.mp (h i j)
  rw [← map_zsmul, ← map_sub, ← e, map_add]
  exact Submodule.add_mem_sup (ha i hx) (hb j hy)

end Sees

/-- Unary interpolation of patchwise integers as an endomorphism,
when detection is available (we'll apply at critical width). -/
theorem exists_unary_of (W : D → Submodule R M) (d : D) (a : I → D) (k : I → ℤ)
    (lift : ∀ z : I → M, (∀ i, z i ∈ W d) → ∃ y ∈ W d, ∀ i, y - z i ∈ W (d - a i))
    (detect : ∀ y ∈ W d, (∀ i, y ∈ W (d - a i)) → y = 0) :
    ∃ f : W d →ₗ[R] W d, ∀ (x : W d) (i : I), (f x).val - k i • x.val ∈ W (d - a i) := by
  have mk (x : W d) : ∃ y : W d, ∀ i, y.val - k i • x.val ∈ W (d - a i) := by
    obtain ⟨y, hy, g⟩ := lift (fun i => k i • x.val) (fun _ => zsmul_mem x.prop _)
    exact ⟨⟨y, hy⟩, g⟩
  choose f hf using mk
  have un (x y : W d) (h : ∀ i, y.val - k i • x.val ∈ W (d - a i)) : f x = y := by
    apply Subtype.ext
    rw [← sub_eq_zero]
    refine detect _ (sub_mem (f x).prop y.prop) (fun i => ?_)
    simpa using sub_mem (hf x i) (h i)
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, hf⟩
  · intro x y
    apply un
    intro i
    rw [Submodule.coe_add, Submodule.coe_add, smul_add, add_sub_add_comm]
    exact add_mem (hf x i) (hf y i)
  · intro c x
    change f (c • x) = c • f x
    apply un
    intro i
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ _ (hf x i)

end

/-- One axis of a mask: a polar partition. -/
structure Clasp (P : Type) [AddCommGroup P] [Lattice P] where
  J : Type
  fin : Fintype J
  piece : J → P
  nonneg : ∀ j, 0 ≤ piece j
  apart : Pairwise (fun j j' => piece j ⊓ piece j' = 0)
  inj : Function.Injective piece

attribute [instance] Clasp.fin

variable {P : Type} [AddCommGroup P] [Lattice P]

def Clasp.total (a : Clasp P) : P := ∑ j, a.piece j

variable {D : Type} [AddCommGroup D]

def Clasp.cuts (a : Clasp P) (u : P →+ D) : a.J → D :=
  fun j => u (a.piece j)

variable [IsOrderedAddMonoid P]

lemma Clasp.total_nonneg (a : Clasp P) : 0 ≤ a.total :=
  Finset.sum_nonneg (fun j _ => a.nonneg j)

lemma Clasp.piece_le (a : Clasp P) (j : a.J) : a.piece j ≤ a.total :=
  Finset.single_le_sum (fun i _ => a.nonneg i) (Finset.mem_univ j)

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
  {W : D → Submodule R M} {G : D → Prop} {d : D}
  {a b c : Clasp P} {u v w : P →+ D} {x y z : M} {k : a.J → b.J → ℤ}

/-- Pair interpolation only needs the two individual unary corners. -/
theorem Sees.exists (ha : Slatted W G u) (hb : Slatted W G v)
    (ga : G (d - u a.total)) (gb : G (d - v b.total)) (hx : x ∈ W d) :
    ∃ y ∈ W d, Sees W d (a.cuts u) (b.cuts v) k x y := by
  choose z hz seen using fun i => hb.interpolate b.nonneg b.apart gb
    (z := fun j => k i j • x) (fun _ => zsmul_mem hx _)
  obtain ⟨y, hy, h⟩ := ha.interpolate a.nonneg a.apart ga hz
  refine ⟨y, hy, fun i j => ?_⟩
  simpa only [sub_add_sub_cancel, Clasp.cuts] using Submodule.add_mem_sup (h i) (seen i j)

theorem Sees.detect (h : Sees W d (a.cuts u) (b.cuts v) k 0 y)
    (ha : Slatted W G u) (hb : Slatted W G v)
    (g : G (d - u a.total - v b.total)) (hy : y ∈ W d) :
    y ∈ W (d - u a.total) ⊔ W (d - v b.total) :=
  ha.detect_pair hb a.nonneg a.apart b.nonneg b.apart g hy
    (fun i j => by simpa only [smul_zero, sub_zero, Clasp.cuts] using h i j)

/-- Two masks using a common unary label agree in a three-cut slot. -/
theorem Sees.shared (f : a.J → ℤ)
    (hy : Sees W d (a.cuts u) (b.cuts v) (fun i _ => f i) x y)
    (hz : Sees W d (a.cuts u) (c.cuts w) (fun i _ => f i) x z)
    (ha : Slatted W G u) (hb : Slatted W G v) (hc : Slatted W G w)
    (gb : G (d - u a.total - v b.total)) (gc : G (d - u a.total - w c.total))
    (xw : x ∈ W d) (yw : y ∈ W d) (zw : z ∈ W d) {N : Submodule R M}
    (na : W (d - u a.total) ≤ N) (nb : W (d - v b.total) ≤ N)
    (nc : W (d - w c.total) ≤ N) : y - z ∈ N := by
  obtain ⟨t, tw, ht⟩ := ha.interpolate a.nonneg a.apart (hb.drop gb b.total_nonneg)
    (z := fun i => f i • x) (fun _ => zsmul_mem xw _)
  have s := hy.sub (Sees.of_left f ht)
  have s' := hz.sub (Sees.of_left f ht)
  rw [sub_self] at s s'
  have m := sup_le na nb (s.detect ha hb gb (sub_mem yw tw))
  have m' := sup_le na nc (s'.detect ha hc gc (sub_mem zw tw))
  simpa only [sub_sub_sub_cancel_right] using sub_mem m m'

/-- Critical corner: unary reading by a linear map. -/
theorem Clasp.unary (ha : Slatted W G u) (hb : Slatted W G v)
    (g : G (d - u a.total - v b.total))
    (za : W (d - u a.total) = ⊥) (zb : W (d - v b.total) = ⊥)
    (f : a.J → ℤ) :
    ∃ l : W d →ₗ[R] W d,
      ∀ x i, (l x).val - f i • x.val ∈ W (d - a.cuts u i) := by
  apply exists_unary_of W d (a.cuts u) f
  · intro z hz
    exact ha.interpolate a.nonneg a.apart (hb.drop g b.total_nonneg) hz
  intro y yw hy
  have mem : y ∈ W (d - u a.total) ⊔ W (d - v b.total) :=
    ha.detect_pair hb a.nonneg a.apart b.nonneg b.apart g yw
      (fun i _ => Submodule.mem_sup_left (hy i))
  rw [za, zb, sup_idem] at mem
  exact mem

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork
