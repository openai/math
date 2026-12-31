module

public import OAI.NumberTheory.Langlands.FRep.Action
public import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.Flat.Basic

/-! Algebra for exact sequences of period representations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality.DFun

open Function

variable {k G : Type} [Field k] [Group G]
variable {A B C : Type}
variable [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
variable {σ : Representation k G A} {τ : Representation k G B} {ν : Representation k G C}
variable {X Y : FRep k G}

variable (X) in
/-- Functoriality in periods. -/
def right (e : A →ₗ[k] B) : PT k k X A →ₗ[k] PT k k X B := PT.map .id e

@[simp] theorem right_tmul (e : A →ₗ[k] B) (x : X) (a : A) :
    right X e (PT.tmul k k x a) = PT.tmul k k x (e a) := rfl

variable (X)

theorem right_surj (e : A →ₗ[k] B) (h : Surjective e) : Surjective (right X e) := by
  intro x
  change x ∈ (right X e).range
  induction x using PT.induction_on with
  | zero => exact zero_mem _
  | add _ _ i j => exact add_mem i j
  | tmul x b => obtain ⟨a, rfl⟩ := h b; exact ⟨PT.tmul k k x a, rfl⟩

theorem right_exact (e : A →ₗ[k] B) (f : B →ₗ[k] C) (h : Exact e f) :
    Exact (right X e) (right X f) :=
  Module.Flat.rTensor_exact X (Module.Flat.lTensor_exact k h)

theorem right_injective (e : A →ₗ[k] B) (h : Injective e) :
    Injective (right X e) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := X) _
    (Module.Flat.lTensor_preserves_injective_linearMap (M := k) _ h)

theorem right_diag (e : σ.IntertwiningMap τ) (g z) :
    right X e.toLinearMap (X.diag σ g z) = X.diag τ g (right X e.toLinearMap z) := by
  induction z using PT.induction_on with
  | zero => simp
  | add _ _ i j => simp only [map_add, i, j]
  | tmul x a =>
    have h : e.toLinearMap (σ g a) = τ g (e.toLinearMap a) := e.isIntertwining ..
    rw [FRep.diag_tmul, right_tmul, right_tmul, FRep.diag_tmul, h]

def D (e : σ.IntertwiningMap τ) : X.periods σ →ₗ[k] X.periods τ :=
  (right X e.toLinearMap).restrict fun x hx g => by rw [← right_diag, hx g]

theorem D_val (e : σ.IntertwiningMap τ) (x : X.periods σ) :
    (D X e x).val = right X e.toLinearMap x := rfl

theorem D_injective (e : σ.IntertwiningMap τ) (h : Injective e) : Injective (D X e) :=
  fun _ _ hz => Subtype.ext (right_injective X e.toLinearMap h (congrArg Subtype.val hz))

theorem D_exact (e : σ.IntertwiningMap τ) (f : τ.IntertwiningMap ν)
    (h : Injective e) (ex : Exact e f) : Exact (D X e) (D X f) := by
  have h' := right_injective X e.toLinearMap h
  have ex' := right_exact X e.toLinearMap f.toLinearMap ex
  intro y
  rw [Subtype.ext_iff, D_val]
  change right X f.toLinearMap y.val = 0 ↔ _
  rw [ex']
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, fun g => h' (by rw [right_diag, hx, y.property g])⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩
theorem D_id (e : σ.IntertwiningMap τ) (f : τ.IntertwiningMap σ)
    (h : LeftInverse f e) : LeftInverse (D X f) (D X e) := by
  have t z : right X f.toLinearMap (right X e.toLinearMap z) = z := by
    induction z using PT.induction_on with
    | zero => simp
    | add _ _ i j => simp only [map_add, i, j]
    | tmul x a => exact congrArg (PT.tmul k k x) (h a)
  exact fun _ => Subtype.ext (t _)

variable (σ τ)

def pairIso : X.periods (σ.prod τ) ≃ₗ[k] (X.periods σ × X.periods τ) :=
  LinearEquiv.ofBijective ((D X (.fst k σ τ)).prod (D X (.snd k σ τ))) <| by
    let i : σ.IntertwiningMap (σ.prod τ) := (.prod (.id _) 0)
    let j : τ.IntertwiningMap (σ.prod τ) := (.prod 0 (.id _))
    have ex := D_exact X i (.snd k σ τ) (fun _ _ h => congrArg Prod.fst h)
      (fun ⟨a, b⟩ => ⟨fun h => ⟨a, Prod.ext rfl h.symm⟩,
        fun ⟨_, h⟩ => congrArg Prod.snd h.symm⟩)
    have i1 := D_id X i (.fst k σ τ) (fun _ => rfl)
    have j2 := D_id X j (.snd k σ τ) (fun _ => rfl)
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨z, rfl⟩ := (ex x).mp (congrArg Prod.snd hx)
      rw [show z = 0 from (i1 z).symm.trans (congrArg Prod.fst hx), map_zero]
    · rintro ⟨a, b⟩
      refine ⟨D X i (a - D X (.fst k σ τ) (D X j b)) + D X j b, ?_⟩
      rw [LinearMap.prod_apply, Function.prod, map_add, map_add, i1 _, j2 _,
        (ex _).mpr ⟨_, rfl⟩, zero_add, sub_add_cancel]

variable {σ τ X}

def left (A : Type) [AddCommGroup A] [Module k A] (f : X.Hom Y) :
    PT k k X A →ₗ[k] PT k k Y A :=
  PT.map f.toLinearMap .id

@[simp] theorem left_tmul (f : X.Hom Y) (x : X) (a : A) :
    left A f (PT.tmul k k x a) = PT.tmul k k (f x) a := rfl

variable (σ) in
theorem left_diag (f : X.Hom Y) (g z) :
    left A f (X.diag σ g z) = Y.diag σ g (left A f z) := by
  induction z using PT.induction_on with
  | zero => simp
  | add _ _ i j => simp only [map_add, i, j]
  | tmul x a => rw [FRep.diag_tmul, left_tmul, left_tmul, FRep.diag_tmul, f.isIntertwining]

theorem left_right (e : A →ₗ[k] B) (f : X.Hom Y) (z) :
    left B f (right X e z) = right Y e (left A f z) := by
  induction z using PT.induction_on with
  | zero => simp
  | add _ _ i j => simp only [map_add, i, j]
  | tmul => rfl

variable (σ) in
def L (f : X.Hom Y) : X.periods σ →ₗ[k] Y.periods σ :=
  (left A f).restrict fun _ hz g => by rw [← left_diag, hz g]

theorem natural (e : σ.IntertwiningMap τ) (f : X.Hom Y) (z) :
    L τ f (D X e z) = D Y e (L σ f z) :=
  Subtype.ext (left_right e.toLinearMap f _)

theorem L_prod (f : X.Hom Y) (h : Surjective (L σ f)) (i : Surjective (L τ f)) :
    Surjective (L (σ.prod τ) f) := by
  intro y
  obtain ⟨x, hx⟩ := h (pairIso σ τ Y y).1
  obtain ⟨z, hz⟩ := i (pairIso σ τ Y y).2
  obtain ⟨w, hw⟩ := (pairIso σ τ X).surjective (x, z)
  refine ⟨w, (pairIso σ τ Y).injective (Prod.ext ?_ ?_)⟩
  · exact (natural (.fst k σ τ) f w).symm.trans
      ((congrArg (L σ f) (congrArg Prod.fst hw)).trans hx)
  · exact (natural (.snd k σ τ) f w).symm.trans
      ((congrArg (L τ f) (congrArg Prod.snd hw)).trans hz)

variable (X)

def unit (a : A) : X →ₗ[k] PT k k X A :=
  (PT.tmul k k).flip a

theorem unit_diag (a : A) (ha : ∀ g, σ g a = a) (g x) :
    unit X a (X.ρ g x) = X.diag σ g (unit X a x) := by
  change _ = X.diag σ g (PT.tmul k k x a)
  rw [FRep.diag_tmul, ha]
  rfl

def retract (l : A →ₗ[k] k) : PT k k X A →ₗ[k] X :=
  (TensorProduct.rid k X).toLinearMap ∘ₗ (PT.equivTensor k k X k).toLinearMap ∘ₗ right X l

@[simp] theorem retract_tmul (l : A →ₗ[k] k) (x : X) (a) :
    retract X l (PT.tmul k k x a) = l a • x := by
  simp [retract]

theorem retract_unit {a : A} {l : A →ₗ[k] k} (h : l a = 1) :
    LeftInverse (retract X l) (unit X a) := by
  intro x
  change retract X l (PT.tmul k k x a) = _
  rw [retract_tmul, h, one_smul]

theorem unit_exact (a : A) (e : A →ₗ[k] B)
    (h : Exact (LinearMap.toSpanSingleton k A a) e) :
    Exact (unit X a) (right X e) := by
  let u := LinearMap.toSpanSingleton k A a
  have hu : u 1 = a := one_smul k _
  have he (z) : right X u z = unit X a (retract X .id z) := by
    induction z using PT.induction_on with
    | zero => simp
    | add _ _ i j => simp only [map_add, i, j]
    | tmul x t =>
      rw [right_tmul, retract_tmul, LinearMap.id_apply, map_smul]
      exact map_smul (PT.tmul k k x) t a
  intro x
  rw [right_exact X u e h]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (he z).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨PT.tmul k k y 1, congrArg (PT.tmul k k y) hu⟩

end OAI.NumberTheory.Langlands.Duality.DFun
