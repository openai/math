module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.MatrixTuples.Border
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Packing template multiplicities

A direct sum of template blocks embeds (here, receives a surjection) into
a product register: the same small active tuple repeated many times. Round up each
template multiplicity separately, with only constant-factor total overhead.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]


open scoped Kronecker

variable {Λ A R : Type}

def repeatMat (R : Type) [DecidableEq R] (M : Matrix A A k) :=
  (1 : Matrix R R k) ⊗ₖ M

variable [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]

omit [DecidableEq A] in
/-- The amplified tuple is the tensor with spectator identities. -/
theorem iso_repeat (L : Λ → Matrix A A k) :
    (ofMatrices fun a => repeatMat R (L a)).Iso ((ofMatrices L).copies R) := by
  refine ⟨LinearEquiv.curry k k R A, fun a v => funext fun r => funext fun i => ?_⟩
  change (repeatMat R (L a)).mulVec v (r,i) = (L a).mulVec (fun j => v (r,j)) i
  simp [Matrix.mulVec, dotProduct, repeatMat, Fintype.sum_prod_type, Matrix.one_apply]

/-- Structured after packing, allowing error through one port.
`r` is spectator size, `b` active size, `p` error width.
`F` is a (split) surjection, up to error a map of tuples. -/
def Packed (s : ℕ) (δ : ℝ) (L : Λ → Matrix A A k) : Prop :=
  ∃ (r b p : ℕ) (G : Λ → Matrix (Fin b) (Fin b) k)
      (F : Matrix A (Fin r × Fin b) k) (T : Matrix (Fin r × Fin b) A k)
      (P : Matrix (Fin p) (Fin r × Fin b) k),
    b ≤ 3*s ∧ r*b ≤ 2 * Fintype.card A ∧
    (p : ℝ) ≤ δ * Fintype.card A ∧
    F * T = 1 ∧
    ∀ a, ∃ E : Matrix A (Fin p) k, L a * F - F * repeatMat (Fin r) (G a) = E * P

namespace Tuple

variable {t u v : Tuple k Λ}

/-- A map of tuples, onto. -/
def Onto (t u : Tuple k Λ) : Prop :=
  ∃ f : t.V →ₗ[k] u.V, Surjective f ∧ ∀ a x, f (t.op a x) = u.op a (f x)

theorem Iso.onto : t.Iso u → t.Onto u :=
  fun ⟨f,h⟩ => ⟨f.toLinearMap, f.surjective, h⟩

theorem Onto.trans (h : t.Onto u) (g : u.Onto v) : t.Onto v := by
  obtain ⟨f,s,h⟩ := h
  obtain ⟨l,p,g⟩ := g
  exact ⟨l ∘ₗ f, p.comp s, fun a x => by simp [h, g]⟩

variable {I J : Type} [Finite I] [Finite J]

theorem group (t : J → Tuple k Λ) (f : I → J) :
    (Tuple.pi (fun j => (t j).copies {i // f i = j})).Iso (Tuple.pi fun i => t (f i)) :=
  ⟨(LinearEquiv.piCurry k (fun j (_ : {i // f i = j}) => (t j).V)).symm.trans
    (LinearEquiv.piCongrLeft' k (fun p => (t p.1).V) (Equiv.sigmaFiberEquiv f)),
    fun _ _ => rfl⟩

theorem fewer (f : I ↪ J) : (t.copies J).Onto (t.copies I) :=
  ⟨LinearMap.pi fun i => LinearMap.proj (f i),
    fun v => ⟨Function.extend f v (fun _ => 0), funext fun i => f.injective.extend_apply v (fun _ => 0) i⟩,
    fun _ _ => rfl⟩

theorem less {t u : I → Tuple k Λ} (h : ∀ i, (t i).Onto (u i)) :
    (Tuple.pi t).Onto (Tuple.pi u) := by
  choose f s p using h
  refine ⟨LinearMap.pi (fun i => f i ∘ₗ LinearMap.proj i), ?_, fun a v =>
    funext fun i => p i a (v i)⟩
  intro v
  choose x hx using fun i => s i (v i)
  exact ⟨x,funext hx⟩

end Tuple

private theorem pack {s d : ℕ} (C : Catalog k Λ) (pos : 0 < s) (size : C.size ≤ s)
    {I : Type} [Fintype I] (f : I → C.Idx)
    (dim : finrank k (Tuple.pi fun i => C.item (f i)).V = d) :
    ∃ (r : ℕ) (t : Tuple k Λ), finrank k t.V ≤ 3*s ∧ r * finrank k t.V ≤ 2*d ∧
      (t.copies (Fin r)).Onto (Tuple.pi fun i => C.item (f i)) := by
  classical
  by_cases h : d ≤ 3*s
  · exact ⟨1, _, dim.le.trans h, by rw [dim]; omega,
      Tuple.Iso.onto ⟨LinearEquiv.funUnique _ _ _, fun _ _ => rfl⟩⟩
  let r := d/s
  have rpos : 0 < r := Nat.div_pos (by omega) pos
  let N := fun j => {i // f i = j}
  let p := fun j => Fin (Fintype.card (N j) / r + 1)
  let t := Tuple.pi fun j => (C.item j).copies (p j)
  have e' : finrank k (Tuple.pi fun j => (C.item j).copies (N j)).V = d :=
    let ⟨e,_⟩ := Tuple.group C.item f
    e.finrank_eq.trans dim
  have b : r * finrank k t.V ≤ d + r*s := by
    refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left r size) d)
    rw [← e']
    change r * finrank k (∀ j, p j → (C.item j).V) ≤ finrank k (∀ j, N j → (C.item j).V) + r * C.size
    simp only [Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, p, Fintype.card_fin, smul_eq_mul]
    rw [Catalog.size, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc, mul_add, mul_one, ← add_mul]
    gcongr
    exact Nat.mul_div_le _ _
  refine ⟨r, t, ?_, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ rpos).mp
    have : d < (r+1)*s := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    rw [Nat.mul_left_comm r 3]
    rw [add_mul, one_mul] at this
    have := Nat.le_mul_of_pos_left s rpos
    omega
  · have : r*s ≤ d := Nat.div_mul_le_self _ _
    omega
  · have e : (t.copies (Fin r)).Iso (Tuple.pi fun j => ((C.item j).copies (p j)).copies (Fin r)) :=
      ⟨Lift.swap (fun j => p j → (C.item j).V), fun _ _ => rfl⟩
    refine e.onto.trans ((Tuple.less ?_).trans (Tuple.group C.item f).onto)
    intro j
    refine (Tuple.flatten (.refl _)).onto.trans (Tuple.fewer ?_)
    apply Nonempty.some
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact ((Nat.div_lt_iff_lt_mul rpos).mp (Nat.lt_succ_self _)).le

private theorem Packed.of_onto {s δ r b}
    (G : Λ → Matrix (Fin b) (Fin b) k) (b1 : b ≤ 3*s) (b2 : r*b ≤ 2 * Fintype.card A)
    {L : Λ → Matrix A A k} {t : Tuple k Λ}
    (o : (ofMatrices (fun a => repeatMat (Fin r) (G a))).Onto t)
    (h : t.Near (ofMatrices L) δ) :
    Packed s δ L := by
  obtain ⟨(f : ((Fin r × Fin b) → k) →ₗ[k] t.V), sur, hf⟩ := o
  obtain ⟨(e : t.V ≃ₗ[k] (A → k)), S, he, dim⟩ := h
  let g := e.toLinearMap ∘ₗ f
  obtain ⟨u,hu⟩ := g.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (e.surjective.comp sur))
  let i := (Module.finBasis k (t.V ⧸ S)).equivFun
  let P := i.toLinearMap ∘ₗ S.mkQ ∘ₗ f
  refine ⟨r, b, _, G, g.toMatrix', u.toMatrix', P.toMatrix', b1, b2, ?_, ?_, fun a => ?_⟩
  · rw [← Module.finrank_pi (R := k), ← e.finrank_eq]
    have := congrArg (Nat.cast : ℕ → ℝ) S.finrank_quotient_add_finrank
    push_cast at this
    linarith
  · rw [← LinearMap.toMatrix'_comp, hu, LinearMap.toMatrix'_id]
  · let x := (L a).toLin' ∘ₗ e.toLinearMap - e.toLinearMap ∘ₗ (t.op a)
    have ker : S ≤ LinearMap.ker x := fun v hv => sub_eq_zero.mpr (he a v hv).symm
    let d := S.liftQ x ker ∘ₗ i.symm.toLinearMap
    have eq : (L a).toLin' ∘ₗ g - g ∘ₗ (repeatMat (Fin r) (G a)).toLin' = d ∘ₗ P := by
      apply LinearMap.ext; intro v
      simp [P, g, d, x]
      exact hf a v
    refine ⟨d.toMatrix', ?_⟩
    simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' eq

variable {L : Λ → Matrix A A k} {C : Catalog k Λ} {s : ℕ} {δ : ℝ}

private theorem Packed.of_border (pos : 0 < s) (size : C.size ≤ s)
    (h : Border C δ 0 (ofMatrices L)) : Packed s δ L := by
  obtain ⟨I, g, f, near⟩ := h
  obtain ⟨r,t,b1,b2,o⟩ := pack C pos size f (d := Fintype.card A) (by
    obtain ⟨e,_⟩ := near
    exact e.finrank_eq.trans (Module.finrank_pi _))
  have iso := (iso_repeat (R := Fin r) t.reg.mat).trans
    (show (t.reg.tuple.copies _).Iso (t.copies (Fin r)) from
      .pi (fun _ => t.iso_reg.symm))
  exact of_onto t.reg.mat b1 b2 (iso.onto.trans o) near

/-- Line-closed criterion to receive all stable approximations. -/
theorem Border.propagate {P : (Λ → Matrix A A k) → Prop}
    (pos : 0 < s) (size : C.size ≤ s)
    (base : ∀ M, Packed s δ M → P M)
    (line : ∀ M d, (∀ x : k, x ≠ 0 → P (M + x • d)) → P M)
    {n} (h : Border C δ n (ofMatrices L)) :
    P L := by
  induction n generalizing L with
  | zero => exact base _ (Packed.of_border pos size h)
  | succ n ih =>
    obtain ⟨(d : Λ → Module.End k (A → k)), h⟩ := h
    let D := fun a => (d a).toMatrix'
    refine line L D (fun x hx => ih ((h x hx).iso ?_))
    refine ⟨LinearEquiv.refl k (A → k), fun a v => ?_⟩
    change ((L a).toLin' + x • d a) v = (L a + x • (d a).toMatrix').toLin' v
    rw [map_add, map_smul, Matrix.toLin'_toMatrix']

end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
