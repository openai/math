module
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Root systems and Weyl densities
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu

open scoped RealInnerProductSpace
open Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {R S T : Finset V} {α β x : V} {A : Set (Finset V)}
variable {Γ : Subgroup (V ≃ₗᵢ[ℝ] V)} {X : AddSubgroup V} {g : V ≃ₗᵢ[ℝ] V}

/-- Hyperplane reflection. -/
def refl (α : V) : V ≃ₗᵢ[ℝ] V := (ℝ ∙ α)ᗮ.reflection

def cart (α x : V) : ℝ := 2 * ⟪α, x⟫ / ⟪α, α⟫

def span (R : Finset V) : Submodule ℝ V := Submodule.span ℝ (R : Set V)

def lattice (R : Finset V) : AddSubgroup V := AddSubgroup.closure (R : Set V)

structure Roots (R : Finset V) : Prop where
  ne : ∀ ⦃α⦄, α ∈ R → α ≠ 0
  reflect : ∀ ⦃α β⦄, α ∈ R → β ∈ R → refl α β ∈ R
  integral : ∀ ⦃α β⦄, α ∈ R → β ∈ R → ∃ z : ℤ, cart α β = z

def Reduced (R : Finset V) : Prop := ∀ α ∈ R, (2 : ℝ) • α ∉ R

structure Full (R S : Finset V) : Prop where
  sub : S ⊆ R
  spans : span S = span R
  roots : Roots S
  red : Reduced S

/-- Weyl group in the ambient space (acts by the identity on the orthogonal complement). -/
def W (R : Finset V) : Subgroup (V ≃ₗᵢ[ℝ] V) := Subgroup.closure (refl '' R)

def act (g : V ≃ₗᵢ[ℝ] V) (S : Finset V) := S.map ⟨g, g.injective⟩

def Conj (R S T : Finset V) : Prop := ∃ g ∈ W R, act g S = T

/-- Weyl-stable collection of reduced spanning subsystems. -/
structure Collection (R : Finset V) (A : Set (Finset V)) : Prop where
  full : ∀ ⦃S⦄, S ∈ A → Full R S
  stable : ∀ ⦃g S⦄, g ∈ W R → S ∈ A → act g S ∈ A

def chord (t : ℝ) : ℝ := ‖1 - Complex.exp (Complex.I * (t : ℂ))‖

def density (R : Finset V) (x : V) : ℝ := ∏ α ∈ R, chord ⟪α, x⟫

structure Integral (X : AddSubgroup V) (R : Finset V) : Prop where
  character : ∀ ⦃α⦄, α ∈ R → α ∈ X
  integral : ∀ ⦃α x⦄, α ∈ R → x ∈ X → ∃ z : ℤ, cart α x = z

structure Input (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) (X : AddSubgroup V) (R : Finset V) : Prop
    extends Integral X R where
  ne : ∀ ⦃α⦄, α ∈ R → α ≠ 0
  reflect : ∀ ⦃α β⦄, α ∈ R → β ∈ R → refl α β ∈ R
  red : Reduced R
  refl_mem : ∀ ⦃α⦄, α ∈ R → refl α ∈ Γ

/-- Indecomposability here is connectivity of the nonorthogonality graph. -/
structure Irreducible (R : Finset V) : Prop where
  nonempty : R.Nonempty
  induction : ∀ P : V → Prop, (∃ α ∈ R, P α) →
    (∀ α ∈ R, ∀ β ∈ R, P α → ⟪α, β⟫ ≠ 0 → P β) → ∀ α ∈ R, P α

structure Component (R S : Finset V) : Prop where
  sub : S ⊆ R
  irred : Irreducible S
  closed : ∀ ⦃α β⦄, α ∈ S → β ∈ R → ⟪α, β⟫ ≠ 0 → β ∈ S

def envelope (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) [Fintype Γ] (R S : Finset V) : Finset V :=
  Finset.univ.biUnion (fun g : Γ => act g.val (R ∪ S))

/-- Γ cannot move any non-reduced component (e.g., no such component repeats). -/
def FixedBC (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) (R : Finset V) : Prop :=
  ∀ C, Component R C → ¬ Reduced C → ∀ g ∈ Γ, act g C = C

/-! ### Exceptional contact test interface -/

/-- Cartan shape specifying types (in zero-based numbering):
* E: chain on 0,…, n−2 and a branch from 2 to n−1.
* F: chain, short first.
* G: short first.

Cartan matrix diagonal 2; off-diagonal minus this natural number. -/
def excEdge (n i j : ℕ) : ℕ :=
  if n = 2 ∧ i = 0 ∧ j = 1 then 3
  else if n = 4 ∧ i = 1 ∧ j = 2 then 2
  else if 6 ≤ n ∧ max i j = n - 1 then if min i j = 2 then 1 else 0
  else if i + 1 = j ∨ j + 1 = i then 1 else 0

structure Exceptional (R : Finset V) {n : ℕ} (a : Fin n → V) : Prop where
  rank : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8
  shape : ∀ i j, cart (a i) (a j) = if i = j then 2 else -(excEdge n i j : ℝ)
  li : LinearIndependent ℝ a
  mem : ∀ i, a i ∈ R
  induction : ∀ P : V → Prop, (∀ i, P (a i)) →
    (∀ i x, x ∈ R → P x → P (refl (a i) x)) → ∀ x ∈ R, P x

/-- How many factors of the density vanish at `2πx`? -/
def contact (x : V) (S : Finset V) : ℕ :=
  (S.filter (fun α => ∃ z : ℤ, ⟪α, x⟫ = z)).card

def ContactTest (R : Finset V) : Prop :=
  ∀ A, Collection R A → A.Nonempty →
    ∃ x : V, ∃ S ∈ A, ∀ T ∈ A, contact x T ≤ contact x S → Conj R S T

/-! ### Basics -/

lemma refl_apply (α x : V) : refl α x = x - cart α x • α := by
  rw [refl, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub]
  simp [cart, two_smul, ← add_smul, two_mul, add_div]

@[simp] lemma refl_inv (α : V) : (refl α)⁻¹ = refl α :=
  Submodule.reflection_inv

@[simp] lemma refl_self (α : V) : refl α α = -α :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg α

@[simp] lemma refl_refl (α x : V) : refl α (refl α x) = x :=
  Submodule.reflection_reflection _ _

@[simp] lemma refl_mul_self (α : V) : refl α * refl α = 1 := Submodule.reflection_mul_reflection _

lemma refl_mem (h : α ∈ R) : refl α ∈ W R := Subgroup.subset_closure ⟨α, h, rfl⟩

lemma mem_span (h : α ∈ R) : α ∈ span R := Submodule.subset_span h

omit [InnerProductSpace ℝ V] in
lemma mem_lattice (h : α ∈ R) : α ∈ lattice R := AddSubgroup.subset_closure h

lemma Roots.neg (h : Roots R) (ha : α ∈ R) : -α ∈ R := by
  simpa using h.reflect ha ha

lemma Roots.double (h : Roots R) (ha : α ∈ R) : cart α α = 2 :=
  mul_div_cancel_right₀ _ (real_inner_self_pos.mpr (h.ne ha)).ne'

lemma mem_act : x ∈ act g S ↔ ∃ y ∈ S, g y = x := Finset.mem_map

@[simp] lemma apply_mem_act : g x ∈ act g S ↔ x ∈ S := by simp [mem_act]

@[simp] lemma one_act (S : Finset V) : act 1 S = S := by ext; simp [mem_act]

lemma mul_act (g h : V ≃ₗᵢ[ℝ] V) (S : Finset V) :
    act (g * h) S = act g (act h S) := by
  unfold act; rw [Finset.map_map]; rfl

@[simp] lemma inv_act_act (g : V ≃ₗᵢ[ℝ] V) (S : Finset V) :
    act (g⁻¹) (act g S) = S := by rw [← mul_act]; simp

@[simp] lemma act_inv_act (g : V ≃ₗᵢ[ℝ] V) (S : Finset V) :
    act g (act (g⁻¹) S) = S := by rw [← mul_act]; simp

lemma conj_refl : Conj R S S := ⟨1, (W R).one_mem, one_act _⟩

lemma Conj.symm (h : Conj R S T) : Conj R T S := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨_, (W R).inv_mem hg, inv_act_act _ _⟩

lemma Conj.trans {U : Finset V} (h : Conj R S T) (k : Conj R T U) : Conj R S U := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨f, hf, rfl⟩ := k
  exact ⟨_, (W R).mul_mem hf hg, mul_act _ _ _⟩

lemma Input.roots (h : Input Γ X R) : Roots R :=
  ⟨h.ne, h.reflect, fun _ _ ha hb => h.integral ha (h.character hb)⟩

lemma Collection.finite (h : Collection R A) : A.Finite :=
  R.powerset.finite_toSet.subset (fun _ hS => Finset.mem_powerset.mpr (h.full hS).sub)

/-- Induction by prepending one reflection. -/
lemma w_induction (P : (V ≃ₗᵢ[ℝ] V) → Prop)
    (base : P 1)
    (step : ∀ α ∈ R, ∀ g ∈ W R, P g → P (refl α * g)) : ∀ g ∈ W R, P g := by
  have aux : ∀ g ∈ W R, ∀ f ∈ W R, P (g * f) ↔ P f := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨α, hα, rfl⟩ := hg
      intro f hf
      refine ⟨fun h => ?_, step α hα f hf⟩
      simpa [← mul_assoc] using step α hα _ ((W R).mul_mem (refl_mem hα) hf) h
    | one => simp
    | mul g h hg hh i j =>
      intro f hf
      rw [mul_assoc, i _ ((W R).mul_mem hh hf), j _ hf]
    | inv g hg i =>
      intro f hf
      simpa using (i _ ((W R).mul_mem ((W R).inv_mem hg) hf)).symm
  intro g hg
  simpa using (aux g hg _ (W R).one_mem).mpr base

lemma Roots.weyl (h : Roots R) (hg : g ∈ W R) (ha : α ∈ R) : g α ∈ R :=
  w_induction (fun g => g α ∈ R) ha (fun _ hx _ _ i => h.reflect hx i) _ hg

lemma Roots.stable (h : Roots R) (hg : g ∈ W R) : act g R = R := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_act.mp hy
    exact h.weyl hg hx
  · simp [act]

@[simp] lemma cart_map (g : V ≃ₗᵢ[ℝ] V) (α x : V) :
    cart (g α) (g x) = cart α x := by simp [cart]

lemma refl_map (g : V ≃ₗᵢ[ℝ] V) (α x : V) :
    refl (g α) (g x) = g (refl α x) := by simp [refl_apply]

lemma refl_map_eq (g : V ≃ₗᵢ[ℝ] V) (α : V) :
    refl (g α) = g * refl α * g⁻¹ := by
  ext y
  obtain ⟨y, rfl⟩ := g.surjective y
  simp [refl_map]

lemma act_mono (g : V ≃ₗᵢ[ℝ] V) (h : S ⊆ T) : act g S ⊆ act g T :=
  Finset.map_subset_map.mpr h

lemma span_act (g : V ≃ₗᵢ[ℝ] V) (S : Finset V) :
    span (act g S) = (span S).map g.toLinearEquiv.toLinearMap := by
  unfold span act
  rw [Submodule.map_span, Finset.coe_map]
  rfl

lemma Roots.act_roots (h : Roots R) (g : V ≃ₗᵢ[ℝ] V) : Roots (act g R) where
  ne x hx := by
    obtain ⟨α, ha, rfl⟩ := mem_act.mp hx
    simpa using h.ne ha
  reflect x y hx hy := by
    obtain ⟨α, ha, rfl⟩ := mem_act.mp hx
    obtain ⟨β, hb, rfl⟩ := mem_act.mp hy
    rw [refl_map, apply_mem_act]
    exact h.reflect ha hb
  integral x y hx hy := by
    obtain ⟨α, ha, rfl⟩ := mem_act.mp hx
    obtain ⟨β, hb, rfl⟩ := mem_act.mp hy
    rw [cart_map]
    exact h.integral ha hb

lemma Reduced.act_red (h : Reduced R) (g : V ≃ₗᵢ[ℝ] V) : Reduced (act g R) := by
  intro x hx
  obtain ⟨α, ha, rfl⟩ := mem_act.mp hx
  rw [← map_smul, apply_mem_act]
  exact h α ha

lemma Full.act_full (h : Full R S) (g : V ≃ₗᵢ[ℝ] V) : Full (act g R) (act g S) :=
  ⟨act_mono g h.sub, by rw [span_act, span_act, h.spans], h.roots.act_roots g, h.red.act_red g⟩

lemma Full.conj (h : Full R S) (r : Roots R) (hc : Conj R S T) : Full R T := by
  obtain ⟨g, hg, rfl⟩ := hc
  simpa only [r.stable hg] using h.act_full g

lemma density_act (g : V ≃ₗᵢ[ℝ] V) (R : Finset V) (x : V) :
    density (act g R) x = density R (g⁻¹ x) := by
  obtain ⟨y, rfl⟩ := g.surjective x
  simp [density, act]

lemma refl_fixed (h : ⟪α, x⟫ = 0) : refl α x = x := by simp [refl_apply, cart, h]

lemma weyl_fixed (hg : g ∈ W R) (hx : x ∈ (span R)ᗮ) : g x = x := by
  refine w_induction (fun g => g x = x) rfl ?_ _ hg
  intro α ha f _ ih
  change refl α (f x) = _
  rw [ih, refl_fixed (hx α (mem_span ha))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
