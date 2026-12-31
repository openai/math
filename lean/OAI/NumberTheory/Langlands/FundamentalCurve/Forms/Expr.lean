module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Symbol
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Expressions

Paper 2 fc:fm:statement. We use tensor over ℚ, rather than locally constant rationals.
The extra balancing relations become null by locality (pass to a clopen cover, on
which they are literal equalities).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory TensorProduct
open scoped TensorProduct

variable {k : Type} [Field k] [Points k]
variable {R S T : CommAlgCat.{0} k}

/-- Raw expressions. -/
abbrev Expr (d : Deco R) := Reals R ⊗[ℚ] Symbol d

namespace Expr

variable {d : Deco R} {d' : Deco S} {d'' : Deco T} {f : R ⟶ S} {g : S ⟶ T}

/-- Rotate. -/
def i : Expr d →ₗ[Reals R] Expr d := AlgebraTensorModule.map .id Symbol.i

@[simp]
theorem i_tmul (a : Reals R) (x : Symbol d) : i (a ⊗ₜ[ℚ] x) = a ⊗ₜ[ℚ] Symbol.i x :=
  AlgebraTensorModule.map_tmul ..

@[simp]
theorem i_i (x : Expr d) : i (i x) = -x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, neg_add]
  | tmul a x => rw [i_tmul, i_tmul, Symbol.i_i, tmul_neg]

/-- Pullback. -/
def map (hf : d.Hom d' f) : Expr d →ₗ[ℝ] Expr d' :=
  AlgebraTensorModule.map (Reals.map f.hom.toRingHom).toLinearMap (Symbol.map hf)

@[simp]
theorem map_tmul (hf : d.Hom d' f) (a : Reals R) (x : Symbol d) :
    map hf (a ⊗ₜ[ℚ] x) = Reals.map f.hom.toRingHom a ⊗ₜ[ℚ] Symbol.map hf x :=
  AlgebraTensorModule.map_tmul ..

theorem map_reals_smul (hf : d.Hom d' f) (a : Reals R) (x : Expr d) :
    map hf (a • x) = Reals.map f.hom.toRingHom a • map hf x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul b x => rw [smul_tmul', map_tmul, map_tmul, smul_tmul', smul_eq_mul,
      smul_eq_mul, map_mul]

@[simp]
theorem map_id (x : Expr d) : map d.hom_id x = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul a x =>
    rw [map_tmul, Symbol.map_id]
    exact congrArg (fun y => y ⊗ₜ[ℚ] x) (Reals.map_id a)

theorem map_comp (hf : d.Hom d' f) (hg : d'.Hom d'' g) (x : Expr d) :
    map (hf.comp hg) x = map hg (map hf x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    rw [map_tmul, map_tmul, map_tmul, Symbol.map_comp]
    rw [← Reals.map_comp]
    rfl

theorem map_i (hf : d.Hom d' f) (x : Expr d) : map hf (i x) = i (map hf x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => rw [i_tmul, map_tmul, map_tmul, i_tmul, Symbol.map_i]

end Expr

namespace Budget

open Filter

/-- A tail billed at the given tolerance. -/
def Tail (b : Budget R) (f : R ⟶ S) {d : Deco S} (x : Symbol d) (t : ℝ) : Prop :=
  ∀ᶠ n in atTop, b.Pays f d (x n) t

/-- Expression with billed tails. -/
def Tiny (b : Budget R) (f : R ⟶ S) {d : Deco S} (N : ℕ) (e : Expr d) (t : ℝ) : Prop :=
  Short (fun u => ∃ a x, ‖a‖ ≤ (N : ℝ) ∧ b.Tail f x t ∧ u = a ⊗ₜ[ℚ] x) N e

variable {d : Deco S} {b b' : Budget R} {f : R ⟶ S} {x : Symbol d} {t t' : ℝ}
variable {e e' : Expr d} {N M : ℕ}

theorem Tail.mono (h : b.Tail f x t) (hbb : b ≤ b') (ht : t ≤ t') : b'.Tail f x t' :=
  Eventually.mono h fun _ h => (h.mono hbb).le ht

theorem Tiny.mono (h : b.Tiny f N e t) (hbb : b ≤ b') (hNM : N ≤ M) (ht : t ≤ t') :
    b'.Tiny f M e t' := by
  refine Short.mono (Short.weaken h hNM) ?_
  rintro _ ⟨a, x, ha, hx, rfl⟩
  exact ⟨_, _, ha.trans (Nat.cast_le.mpr hNM), hx.mono hbb ht, rfl⟩

theorem Tiny.zero : b.Tiny f N (0 : Expr d) t := Short.zero

theorem Tiny.add (h : b.Tiny f N e t) (h' : b'.Tiny f M e' t) :
    (b.merge b').Tiny f (N + M) (e + e') t := by
  refine Short.add (Short.mono h ?_) (Short.mono h' ?_)
  · rintro _ ⟨a, x, ha, hx, rfl⟩
    exact ⟨_, _, ha.trans (Nat.cast_le.mpr (Nat.le_add_right ..)),
      hx.mono (le_merge_left ..) le_rfl, rfl⟩
  · rintro _ ⟨a, x, ha, hx, rfl⟩
    exact ⟨_, _, ha.trans (Nat.cast_le.mpr (Nat.le_add_left ..)),
      hx.mono (le_merge_right ..) le_rfl, rfl⟩

theorem Tiny.reals_smul (h : b.Tiny f N e t) {a : Reals S}
    (hNM : N ≤ M) (ha : ‖a‖ * N ≤ (M : ℝ)) :
    b.Tiny f M (a • e) t := by
  refine Short.map (Short.weaken h hNM) (DistribSMul.toAddMonoidHom _ a) ?_
  rintro _ ⟨r, x, hr, hx, rfl⟩
  exact ⟨a * r, x, (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans ha),
    hx, smul_tmul' ..⟩

theorem Tail.turn (h : b.Tail f x t) : b.turn.Tail f (Symbol.i x) t :=
  Eventually.mono h fun _ h => h.turn

theorem Tiny.turn (h : b.Tiny f N e t) : b.turn.Tiny f N (Expr.i e) t := by
  refine Short.map h _ ?_
  rintro _ ⟨a, x, ha, hx, rfl⟩
  exact ⟨_, _, ha, hx.turn, Expr.i_tmul ..⟩

variable {R' : CommAlgCat k} {f' : R' ⟶ T} {d' : Deco T} {g : R ⟶ R'} {j : S ⟶ T}

theorem Tail.map (h : b.Tail f x t) (comm : f ≫ j = g ≫ f') (hj : d.Hom d' j) :
    (b.map g).Tail f' (Symbol.map hj x) t :=
  Eventually.mono h fun _ h => h.map comm hj

theorem Tiny.map (h : b.Tiny f N e t) (comm : f ≫ j = g ≫ f') (hj : d.Hom d' j) :
    (b.map g).Tiny f' N (Expr.map hj e) t := by
  refine Short.map h _ ?_
  rintro _ ⟨a, x, ha, hx, rfl⟩
  exact ⟨_, _, (Reals.norm_map_le ..).trans ha, hx.map comm hj, Expr.map_tmul ..⟩

theorem Tiny.post (h : b.Tiny f N e t) (hj : d.Hom d' j) :
    b.Tiny (f ≫ j) N (Expr.map hj e) t := by
  rw [← b.map_id]
  exact h.map (Category.id_comp _).symm hj

end Budget
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
