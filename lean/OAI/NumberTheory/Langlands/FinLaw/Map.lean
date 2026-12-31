module

public import OAI.NumberTheory.Langlands.FinLaw.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Operations on finite laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FinLaw

variable {α β γ δ : Type*}

open scoped Classical in
/-- Law concentrated at one atom. -/
def single (x : α) : FinLaw α where
  mass y := if x = y then 1 else 0
  support := {x}
  nonneg _ := by split <;> simp
  sum_one := by simp
  mem_support {y} := by split <;> rename_i h <;> simp [eq_comm (a := y), h]

lemma single_apply [DecidableEq α] (x y : α) :
    single x y = if x = y then 1 else 0 := by
  unfold single
  dsimp
  congr

@[simp] lemma support_single (x : α) : (single x).support = {x} := rfl

@[simp] lemma expect_single (x : α) (f) : (single x).expect f = f x := by
  classical
  simp [expect_def, single_apply]

instance [Nonempty α] : Nonempty (FinLaw α) := Nonempty.map single inferInstance

open scoped Classical in
/-- Mixture over `p`. -/
def bind (p : FinLaw α) (q : α → FinLaw β) : FinLaw β :=
  ofSupport
    (fun y => p.expect (fun x => q x y))
    (p.support.biUnion (fun x => (q x).support))
    (fun y => p.expect_nonneg (fun x _ => (q x).nonneg y))
    (by
      rw [← expect_sum, ← p.expect_const 1]
      exact p.expect_congr fun x hx => (q x).sum_one_of_subset fun y hy =>
        Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)
    (by
      intro y hy
      rw [← p.expect_const 0]
      exact p.expect_congr fun x hx => (q x).eq_zero fun hm =>
        hy (Finset.mem_biUnion.mpr ⟨x, hx, hm⟩))

section Bind

variable (p : FinLaw α) (q : α → FinLaw β)

lemma bind_apply (y) : p.bind q y = p.expect (fun x => q x y) := rfl

lemma mem_support_bind (y) : y ∈ (p.bind q).support ↔ ∃ x ∈ p.support, y ∈ (q x).support := by
  rw [mem_support, bind_apply, expect_pos_iff p (fun x _ => (q x).nonneg y)]
  exact exists_congr fun x => and_congr Iff.rfl (q x).mem_support.symm

@[simp] lemma expect_bind (f) :
    (p.bind q).expect f = p.expect (fun x => (q x).expect f) := by
  rw [expect_def]
  simp only [bind_apply, ← expect_mul_const, ← expect_sum]
  exact p.expect_congr fun x hx =>
    Eq.symm <| (q x).expect_of_subset (fun y hy => (p.mem_support_bind q y).mpr ⟨x,hx,hy⟩) f

lemma prob_bind (s) : (p.bind q).prob s = p.expect (fun x => (q x).prob s) :=
  expect_bind ..

@[simp] lemma bind_single : p.bind single = p :=
  ext_expect fun _ => by simp

@[simp] lemma single_bind (x) : (single x).bind q = q x :=
  ext_expect fun _ => by simp

@[simp] lemma bind_const (r : FinLaw β) : p.bind (fun _ => r) = r :=
  ext_expect fun _ => by simp

lemma bind_assoc (r : β → FinLaw γ) :
    (p.bind q).bind r = p.bind (fun x => (q x).bind r) :=
  ext_expect fun _ => by simp

end Bind

/-- Push a law forward along a function. -/
def map (p : FinLaw α) (X : α → β) : FinLaw β :=
  p.bind fun x => single (X x)

section Map

variable (p : FinLaw α) (X : α → β)

@[simp] lemma expect_map (f) : (p.map X).expect f = p.expect (fun x => f (X x)) := by
  simp [map]

lemma prob_map (s) : (p.map X).prob s = p.prob (X ⁻¹' s) := by
  classical
  simp [prob_eq_expect]

lemma map_apply (y) : p.map X y = p.prob {x | X x = y} := by
  rw [← prob_singleton, prob_map]
  rfl

lemma mem_support_map (y) : y ∈ (p.map X).support ↔ ∃ x ∈ p.support, X x = y := by
  rw [mem_support, map_apply, prob_pos_iff]
  rfl

lemma map_mem {x} (hx : x ∈ p.support) : X x ∈ (p.map X).support :=
  (mem_support_map p X _).mpr ⟨x,hx,rfl⟩

lemma support_map [DecidableEq β] : (p.map X).support = p.support.image X :=
  Finset.ext fun _ => by rw [mem_support_map, Finset.mem_image]

lemma map_apply_of_injective (hX : Function.Injective X) (x) : p.map X (X x) = p x := by
  simp_rw [map_apply, hX.eq_iff]
  exact prob_singleton p x

lemma map_equiv_apply (e : α ≃ β) (y) : p.map e y = p (e.symm y) := by
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [map_apply_of_injective _ _ e.injective, e.symm_apply_apply]

@[simp] lemma map_id : p.map id = p := bind_single _

@[simp] lemma map_id' : p.map (fun x => x) = p := bind_single _

@[simp] lemma map_const (y : β) : p.map (fun _ => y) = single y := p.bind_const _

@[simp] lemma map_single (x) : (single x).map X = single (X x) := single_bind _ _

lemma map_map (f : β → γ) : (p.map X).map f = p.map (fun x => f (X x)) :=
  ext_expect fun _ => by simp

lemma map_comp (f : β → γ) : p.map (f ∘ X) = (p.map X).map f :=
  (map_map p X f).symm

lemma map_congr {X Y : α → β} (h : ∀ x ∈ p.support, X x = Y x) :
    p.map X = p.map Y := by
  refine ext_expect fun f => ?_
  rw [expect_map, expect_map]
  exact p.expect_congr fun x hx => congrArg f (h x hx)

lemma map_bind (q : α → FinLaw γ) (f : γ → δ) :
    (p.bind q).map f = p.bind (fun x => (q x).map f) := bind_assoc ..

lemma bind_map (q : β → FinLaw γ) :
    (p.map X).bind q = p.bind (fun x => q (X x)) :=
  ext_expect fun _ => by simp

end Map

/-- Product law. -/
def prod (p : FinLaw α) (q : FinLaw β) : FinLaw (α × β) where
  mass z := p z.1 * q z.2
  support := p.support ×ˢ q.support
  nonneg _ := mul_nonneg (p.nonneg _) (q.nonneg _)
  sum_one := by
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, q.sum_one, mul_one, p.sum_one]
  mem_support := by
    intro z
    rw [Finset.mem_product, p.mem_support, q.mem_support, mul_pos_iff,
      or_iff_left (fun h => (p.nonneg _).not_gt h.1)]

section Prod

variable (p : FinLaw α) (q : FinLaw β)

@[simp] lemma prod_apply (z) : p.prod q z = p z.1 * q z.2 := rfl

@[simp] lemma support_prod : (p.prod q).support = p.support ×ˢ q.support := rfl

lemma expect_prod (f) :
    (p.prod q).expect f = p.expect (fun x => q.expect (fun y => f (x,y))) := by
  simp only [expect_def, support_prod, prod_apply, Finset.sum_product, Finset.mul_sum, mul_assoc]

lemma expect_prod' (f) :
    (p.prod q).expect f = q.expect (fun y => p.expect (fun x => f (x,y))) := by
  rw [expect_prod, p.expect_comm q (fun x y => f (x,y))]

@[simp] lemma map_fst_prod : (p.prod q).map Prod.fst = p :=
  ext_expect fun _ => by simp [expect_prod]

@[simp] lemma map_snd_prod : (p.prod q).map Prod.snd = q :=
  ext_expect fun _ => by simp [expect_prod]

@[simp] lemma map_swap_prod : (p.prod q).map Prod.swap = q.prod p :=
  ext_expect fun _ => by rw [expect_map, expect_prod, expect_prod']; rfl

lemma map_prod (X : α → γ) (Y : β → δ) :
    (p.prod q).map (fun z => (X z.1, Y z.2)) = (p.map X).prod (q.map Y) :=
  ext_expect fun _ => by simp [expect_prod]

lemma prod_eq_bind : p.prod q = p.bind (fun x => q.map (fun y => (x,y))) :=
  ext_expect fun _ => by simp [expect_prod]

lemma expect_mul_prod (f : α → ℝ) (g : β → ℝ) :
    (p.prod q).expect (fun z => f z.1 * g z.2) = p.expect f * q.expect g := by
  simp only [expect_prod, expect_const_mul, expect_mul_const]

end Prod

/-- `X` and `Y` are independent under `p`. -/
def Indep (p : FinLaw α) (X : α → β) (Y : α → γ) : Prop :=
  p.map (fun x => (X x, Y x)) = (p.map X).prod (p.map Y)

/-- Uniform distribution. -/
def unif (α : Type*) [Finite α] [Nonempty α] : FinLaw α :=
  letI := Fintype.ofFinite α
  ofFintype (fun _ => (Nat.card α : ℝ)⁻¹) (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

section Unif

variable [Nonempty α] [Nonempty β]

lemma unif_apply [Finite α] (x : α) : unif α x = (Nat.card α : ℝ)⁻¹ := rfl

@[simp] lemma mem_support_unif [Finite α] (x : α) : x ∈ (unif α).support := by
  rw [mem_support, unif_apply, inv_pos, Nat.cast_pos]
  exact Nat.card_pos

lemma support_unif (α : Type*) [Nonempty α] [Fintype α] : (unif α).support = Finset.univ := by
  ext; simp

lemma expect_unif [Fintype α] (f : α → ℝ) :
    (unif α).expect f = (Nat.card α : ℝ)⁻¹ * ∑ x, f x := by
  simp only [expect_univ, unif_apply, Finset.mul_sum]

variable [Finite α] [Finite β]

lemma unif_prod (α β : Type*) [Nonempty α] [Nonempty β] [Finite α] [Finite β] :
    unif (α × β) = (unif α).prod (unif β) :=
  ext fun _ => by rw [prod_apply, unif_apply, unif_apply, unif_apply, Nat.card_prod,
    Nat.cast_mul, mul_inv]

lemma map_unif_equiv (e : α ≃ β) : (unif α).map e = unif β :=
  ext fun _ => by rw [map_equiv_apply, unif_apply, unif_apply, Nat.card_congr e]

lemma prob_unif (s : Set α) : (unif α).prob s = Nat.card s / (Nat.card α : ℝ) := by
  classical
  have hs : s.Finite := Set.toFinite _
  rw [Nat.card_eq_card_finite_toFinset hs]
  conv_lhs => rw [← hs.coe_toFinset, prob_finset]
  simp only [unif_apply, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end Unif

end OAI.NumberTheory.Langlands.FinLaw
