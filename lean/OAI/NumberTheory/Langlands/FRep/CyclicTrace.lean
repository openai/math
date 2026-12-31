module

public import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# Trace on the category of representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {k : Type} [Field k] {G : Type*} [Group G]

/-- Cyclic trace law on the category of representations. -/
structure CyclicTrace (T : ∀ X : FRep k G, X.Hom X → k) : Prop where
  add (X) (f g : X.Hom X) : T X (f + g) = T X f + T X g
  smul (X) (c : k) (f : X.Hom X) : T X (c • f) = c * T X f
  comp {X Y : FRep k G} (f : X.Hom Y) (g : Y.Hom X) :
    T X (g.comp f) = T Y (f.comp g)

theorem cyclicTrace_char (k : Type) [Field k] (g : G) :
    CyclicTrace fun X : FRep k G => fun f => LinearMap.trace k X (f.toLinearMap ∘ₗ X.ρ g) where
  add X f h := map_add (LinearMap.trace k X) (f.toLinearMap ∘ₗ X.ρ g) (h.toLinearMap ∘ₗ X.ρ g)
  smul X c f := map_smul (LinearMap.trace k X) c (f.toLinearMap ∘ₗ X.ρ g)
  comp {X Y} f h := by
    change LinearMap.trace k X (h.toLinearMap ∘ₗ (f.toLinearMap ∘ₗ X.ρ g)) = _
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, ← h.2 g]
    rfl

namespace CyclicTrace

variable {T : ∀ X : FRep k G, X.Hom X → k} (h : CyclicTrace T)

include h

theorem sum (X : FRep k G) {ι : Type*} (s : Finset ι) (f : ι → X.Hom X) :
    T X (∑ i ∈ s, f i) = ∑ i ∈ s, T X (f i) :=
  map_sum (⟨⟨_, h.add X⟩, h.smul X⟩ : X.Hom X →ₗ[k] k) f s

theorem range (X : FRep k G) (f : X.Hom X) (hf : ∀ x, f (f x) = f x) :
    T (X.sub f.range) (.id _) = T X f := by
  refine Eq.trans ?_ (h.comp (X.subtype f.range) f.rangeRestrict)
  congr 1; apply DFunLike.ext
  rintro ⟨_, x, rfl⟩
  exact Subtype.ext (hf x).symm

theorem through {ι : Type*} [Fintype ι] (X : FRep k G) (f : X.Hom X)
    (Y : ι → FRep k G) (l : ∀ i, X.Hom (Y i)) (r : ∀ i, (Y i).Hom X)
    (hf : ∀ x, ∑ i, r i (l i x) = f x) :
    T X f = ∑ i, T (Y i) ((l i).comp (r i)) := by
  have : ∑ i, (r i).comp (l i) = f :=
    DFunLike.ext _ _ fun x => by rw [Representation.IntertwiningMap.sum_apply]; exact hf x
  rw [← this, h.sum]
  exact Finset.sum_congr rfl fun _ _ => h.comp ..

theorem pi_id {ι : Type} [Fintype ι] (X : ι → FRep k G) :
    T (pi X) (.id _) = ∑ i, T (X i) (.id _) := by
  classical
  let l (i) : (pi X).Hom (X i) := Hom.mk' _ _ (LinearMap.proj i) fun _ _ => rfl
  let M (j) := (X j).V
  let r (i) : (X i).Hom (pi X) := Hom.mk' _ _ (LinearMap.single k M i) fun g x =>
    funext fun j => by
      change Pi.single (M := M) i _ j = (X j).ρ g (Pi.single (M := M) i x j)
      by_cases hj : j = i
      · subst j; rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]
  rw [h.through _ _ X l r]
  · refine Finset.sum_congr rfl fun i _ => congrArg _ (DFunLike.ext _ _ fun x => ?_)
    exact Pi.single_eq_same (M := M) i x
  · exact fun x => Finset.univ_sum_single x

end CyclicTrace

variable (X : FRep k G) {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

def tensorEnd (f : X.Hom X) (g : V →ₗ[k] V) :
    (X.tensor (trivial k G V)).Hom (X.tensor (trivial k G V)) :=
  f.tensorMap (Hom.mk' _ _ g fun _ _ => rfl)

theorem tensorEnd_tmul (f : X.Hom X) (g : V →ₗ[k] V) (x v) :
    X.tensorEnd f g (x ⊗ₜ[k] v) = f x ⊗ₜ[k] g v := rfl

theorem CyclicTrace.tensorEnd {T : ∀ X : FRep k G, X.Hom X → k} (h : CyclicTrace T)
    (f : X.Hom X) (g : V →ₗ[k] V) :
    T _ (X.tensorEnd f g) = T X f * LinearMap.trace k V g := by
  classical
  let b := Module.finBasis k V
  let Y := X.tensor (trivial k G V)
  let l (i) : Y.Hom X := Hom.mk' _ _
    ((TensorProduct.rid k X).toLinearMap ∘ₗ TensorProduct.map f.toLinearMap ((b.coord i).comp g))
    (fun s z => by
      induction z using TensorProduct.inductionOn with
      | add _ _ h h' => rw [map_add, map_add, h, h', map_add, map_add]
      | tmul x v =>
        change b.repr (g v) i • f (X.ρ s x) = X.ρ s (b.repr (g v) i • f x)
        rw [f.comm, map_smul])
  let r (i) : X.Hom Y := Hom.mk' _ _ ((TensorProduct.mk k X V).flip (b i)) fun _ _ => rfl
  rw [h.through _ _ (fun _ => X) l r, LinearMap.trace_eq_matrix_trace k b g, Matrix.trace,
    mul_comm, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← h.smul]
    exact congrArg _ (DFunLike.ext _ _ fun _ => rfl)
  · intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, Finset.sum_add_distrib, h, h']
    | tmul x v =>
      rw [tensorEnd_tmul]
      change (∑ i, (b.repr (g v) i • f x) ⊗ₜ[k] b i) = _
      simp only [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, b.sum_repr]

end OAI.NumberTheory.Langlands.FRep
namespace OAI.NumberTheory.Langlands.FRep

variable {k H : Type} [Field k] {G : Type*} [Group G] [Group H] [Fintype H]
  (X : FRep k G) (u : H → X.Hom X)

def averageEnd : X.Hom X := (Fintype.card H : k)⁻¹ • ∑ h, u h

/-- Image of an averaging projector; assumes multiplicativity and char zero. -/
def averageRange : FRep k G := X.sub (X.averageEnd u).range

open _root_.Representation

variable [CharZero k]

theorem averageEnd_fixed (x : X) (hx : ∀ h, u h x = x) :
    X.averageEnd u x = x := by
  have h : (Fintype.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [averageEnd, IntertwiningMap.smul_apply, IntertwiningMap.sum_apply,
    hx, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ h, one_smul]

variable (hu : ∀ g h x, u g (u h x) = u (g*h) x)
include hu

omit [CharZero k] in
theorem fixed_averageEnd (x : X) (g : H) :
    u g (X.averageEnd u x) = X.averageEnd u x := by
  simp only [averageEnd, IntertwiningMap.smul_apply, IntertwiningMap.sum_apply,
    map_smul, map_sum, hu]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft g) (fun h => u h x))

theorem mem_averageRange (x : X) :
    x ∈ (X.averageEnd u).range ↔ ∀ h, u h x = x :=
  ⟨by rintro ⟨y, rfl⟩; exact X.fixed_averageEnd u hu y,
    fun hx => ⟨_, X.averageEnd_fixed u x hx⟩⟩

theorem CyclicTrace.averageRange {T : ∀ X : FRep k G, X.Hom X → k} (ht : CyclicTrace T) :
    T (X.averageRange u) (.id _) = (Fintype.card H : k)⁻¹ * ∑ h, T X (u h) := by
  rw [FRep.averageRange, ht.range]
  · rw [averageEnd, ht.smul, ht.sum]
  exact fun x => X.averageEnd_fixed u _ (X.fixed_averageEnd u hu x)

end OAI.NumberTheory.Langlands.FRep
