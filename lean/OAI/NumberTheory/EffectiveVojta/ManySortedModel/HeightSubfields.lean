module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberField

/-!
# Subfields defined by height

For `H` positive unlimited, we can take all elements with height
`O(H)`, `o(H)`, or `O(1)`, getting subfields by height inequalities.
These are external in general.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable [M.Basic] [M.NumberFieldTheory K] {H : M.R}

/-- Form a subfield by cutting out a growth condition on heights. The
condition needs to hold of 1 and be additive and downward-closed on the
nonnegative cone. -/
def heightField (P : M.R → Prop) (one : P 1)
    (add : ∀ {x y}, P x → P y → P (x + y))
    (mono : ∀ {x y}, P x → 0 ≤ y → y ≤ x → P y) :
    Subfield (M.ty K) where
  carrier := {x | P (M.height x)}
  zero_mem' := mono one (M.height_nonneg _) (by simp)
  one_mem' := mono one (M.height_nonneg _) (by simp)
  neg_mem' := fun {x} hx => mono hx (M.height_nonneg _) (M.height_neg x).le
  inv_mem' := fun x hx => mono hx (M.height_nonneg _) (M.height_inv x).le
  mul_mem' := fun hx hy =>
    mono (add hx hy) (M.height_nonneg _) (M.height_mul_le _ _)
  add_mem' := fun hx hy =>
    mono (add one (add hx hy)) (M.height_nonneg _) <|
      (M.height_add_le _ _).trans <| add_le_add_left (by
        linarith only [M.log_le_sub_one_of_pos zero_lt_two]) _

/-- Height is `O(1)`. -/
def limitedField : Subfield (M.ty K) :=
  M.heightField K Limited Limited.one Limited.add Limited.of_le

/-- Height is `o(H)`. -/
def smallField (h : Unlimited H) : Subfield (M.ty K) :=
  M.heightField K (Little H) (Limited.one.little h) Little.add Little.of_le

/-- Height is `O(H)`. -/
def modestField (h : Unlimited H) : Subfield (M.ty K) :=
  M.heightField K (Modest H) (Limited.one.modest h) Modest.add Modest.of_le

lemma limited_height_natCast (n : ℕ) : Limited (M.height (n : M.ty K)) :=
  natCast_mem (M.limitedField K) n

variable {M K} {h : Unlimited H} {x : M.ty K}

lemma mem_limitedField : x ∈ M.limitedField K ↔ Limited (M.height x) := .rfl

lemma mem_smallField : x ∈ M.smallField K h ↔ Little H (M.height x) := .rfl

lemma mem_modestField : x ∈ M.modestField K h ↔ Modest H (M.height x) := .rfl

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
