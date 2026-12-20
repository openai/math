module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open Filter Topology

/-- Normalization regime. Label log size is multiplied by `weight`, then passed
to ultralimit. Only labels of bounded normalized log size are used. -/
structure Scale where
  /-- Index type for the ultralimit. -/
  idx : Type
  /-- Ultrafilter. -/
  ul : Ultrafilter idx
  /-- Multiplier of log label size. -/
  weight : idx → ℝ
  nonneg : ∀ i, 0 ≤ weight i

namespace Scale

variable (s : Scale)

/-- Filter of index sets used for limits. -/
abbrev l : Filter s.idx := s.ul

/-- Normalized log size. -/
def cost (x : s.idx → Type) (i : s.idx) : ℝ :=
  s.weight i * Real.log (Nat.card (x i))

lemma cost_nonneg (x : s.idx → Type) (i : s.idx) : 0 ≤ s.cost x i := by
  unfold cost
  refine mul_nonneg (s.nonneg i) ?_
  rcases Nat.eq_zero_or_pos (Nat.card (x i)) with h | h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt h)

/-- The regime of single, fixed labels. -/
abbrev single : Scale where
  idx := Unit
  ul := pure ()
  weight _ := 1
  nonneg _ := by positivity

end Scale

/-- Family of labels. -/
structure Reg (s : Scale) where
  /-- Label type at each index. -/
  carrier : s.idx → Type
  [group : ∀ i, AddCommGroup (carrier i)]
  [finite : ∀ i, Finite (carrier i)]
  bd : ∃ M : ℝ, ∀ᶠ i in s.l, s.cost carrier i ≤ M

attribute [instance] Reg.group Reg.finite

variable {s : Scale}

instance : CoeFun (Reg s) (fun _ => s.idx → Type) := ⟨Reg.carrier⟩

namespace Reg

variable (A B : Reg s)

/-- Rate (rank, limiting normalized log size). -/
def rate : ℝ := s.l.limUnder (s.cost A)

lemma tendsto_rate : Tendsto (s.cost A) s.l (𝓝 A.rate) := by
  apply tendsto_nhds_limUnder
  obtain ⟨M, h⟩ := A.bd
  let u := s.ul.map (s.cost A)
  have h' : Set.Icc 0 M ∈ (u : Filter ℝ) :=
    show ∀ᶠ i in s.l, s.cost A i ∈ Set.Icc 0 M from
    h.mono (fun i hi => ⟨s.cost_nonneg _ _, hi⟩)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds u (le_principal_iff.mpr h')
  exact ⟨x, hx⟩

lemma rate_nonneg : 0 ≤ A.rate :=
  ge_of_tendsto' A.tendsto_rate (s.cost_nonneg _)

lemma rate_single (A : Reg Scale.single) :
    A.rate = Real.log (Nat.card (A ())) := by
  refine tendsto_nhds_unique A.tendsto_rate ?_
  refine tendsto_const_nhds.congr' <| Eventually.of_forall ?_
  rintro ⟨⟩
  simp [Scale.cost, Scale.single]

/-- Register constructor for a single given finite abelian group. -/
abbrev of (α : Type) [AddCommGroup α] [Finite α] : Reg Scale.single where
  carrier _ := α
  bd := by
    exact ⟨Real.log (Nat.card α), by simp [Scale.cost, Scale.single]⟩

/-- Forget growth, taking a single component of the family. -/
abbrev comp (i : s.idx) : Reg Scale.single := of (A i)

/-- Ad hoc group structure for nongroup labels; useful in `letI`. -/
@[implicit_reducible] def anyGroup (α : Type) [Nonempty α] [Finite α] : AddCommGroup α := by
  haveI : NeZero (Nat.card α) := ⟨Nat.card_pos.ne'⟩
  exact (Finite.equivFin α).addCommGroup

/-- The one-letter register. -/
abbrev unit (s : Scale) : Reg s where
  carrier _ := Unit
  bd := ⟨0, by simp [Scale.cost]⟩

@[simp] lemma rate_unit : (unit s).rate = 0 := by
  refine tendsto_nhds_unique (unit s).tendsto_rate ?_
  refine tendsto_const_nhds.congr' <| Eventually.of_forall ?_
  intro i
  simp [Scale.cost]

lemma cost_prod (i : s.idx) :
    s.cost (fun i => A i × B i) i = s.cost A i + s.cost B i := by
  unfold Scale.cost
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, mul_add]
  all_goals exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-- Product of registers. -/
abbrev prod : Reg s where
  carrier i := A i × B i
  bd := by
    obtain ⟨M, h⟩ := A.bd
    obtain ⟨N, k⟩ := B.bd
    use M + N
    filter_upwards [h, k] with i hi ki
    rw [cost_prod]
    exact add_le_add hi ki

end Reg

/-- Product of label registers. -/
scoped infixr:35 " ×ₑ " => Reg.prod

@[simp] lemma Reg.rate_prod (A B : Reg s) : (A ×ₑ B).rate = A.rate + B.rate :=
  tendsto_nhds_unique (A ×ₑ B).tendsto_rate <|
    (A.tendsto_rate.add B.tendsto_rate).congr' <|
      Eventually.of_forall fun i => (A.cost_prod B i).symm

/-- Value functions between labels. -/
abbrev Value (A B : Reg s) := ∀ i, A i → B i

/-- Arbitrary bijections between labels. -/
abbrev Gate (A B : Reg s) := ∀ i, A i ≃ B i

/-- Additive map between labels. -/
abbrev RHom (A B : Reg s) := ∀ i, A i →+ B i

/-- Additive isomorphism between labels. -/
abbrev RIso (A B : Reg s) := ∀ i, A i ≃+ B i

variable {A B C D : Reg s}

namespace Gate

lemma rate_eq (g : Gate A B) : A.rate = B.rate := by
  unfold Reg.rate
  congr 1
  exact funext fun i => by unfold Scale.cost; rw [Nat.card_congr (g i)]

/-- Identity wiring. -/
def refl (A : Reg s) : Gate A A := fun _ => Equiv.refl _

/-- Inverted wiring. -/
def symm (g : Gate A B) : Gate B A := fun i => (g i).symm

/-- Sequential composition. -/
def trans (g : Gate A B) (h : Gate B C) : Gate A C :=
  fun i => (g i).trans (h i)

/-- Parallel wiring. -/
def prod (g : Gate A B) (h : Gate C D) : Gate (A ×ₑ C) (B ×ₑ D) :=
  fun i => Equiv.prodCongr (g i) (h i)

/-- Swap the two registers. -/
def swap (A B : Reg s) : Gate (A ×ₑ B) (B ×ₑ A) :=
  fun _ => Equiv.prodComm _ _

/-- Reassociate from left to right. -/
def assoc (A B C : Reg s) : Gate ((A ×ₑ B) ×ₑ C) (A ×ₑ B ×ₑ C) :=
  fun _ => Equiv.prodAssoc _ _ _

/-- Drop a trivial second register. -/
def runit (A : Reg s) : Gate (A ×ₑ Reg.unit s) A :=
  fun _ => Equiv.prodPUnit _

/-- Swap the middle two of four factors (on individual types). -/
@[simps] def shuffle {a b c d : Type} :
    ((a × b) × c × d) ≃ ((a × c) × b × d) where
  toFun x := ((x.1.1, x.2.1), x.1.2, x.2.2)
  invFun x := ((x.1.1, x.2.1), x.1.2, x.2.2)

/-- Controlled gate on individual types, preserving its control input. -/
@[simps] def ctrlProd {a b c : Type} (f : a → (b ≃ c)) :
    a × b ≃ a × c where
  toFun x := (x.1, f x.1 x.2)
  invFun x := (x.1, (f x.1).symm x.2)
  left_inv := by intro; simp
  right_inv := by intro; simp

/-- Middle-four interchange of registers. -/
def inter (A B C D : Reg s) :
    Gate ((A ×ₑ B) ×ₑ C ×ₑ D) ((A ×ₑ C) ×ₑ B ×ₑ D) :=
  fun _ => shuffle

/-- General controlled gate: label of `A` controls bijection on the second register. -/
def ctrl (f : ∀ i, A i → (B i ≃ C i)) :
    Gate (A ×ₑ B) (A ×ₑ C) :=
  fun i => ctrlProd (f i)

def shear (f : Value A B) : Gate (A ×ₑ B) (A ×ₑ B) :=
  ctrl fun i a => Equiv.addRight (f i a)

/-- Read the output (forget invertibility). -/
def val (g : Gate A B) : Value A B := fun i => g i

@[simp] lemma refl_eval (A : Reg s) (i : s.idx) :
    refl A i = Equiv.refl _ := rfl
@[simp] lemma symm_eval (g : Gate A B) (i : s.idx) :
    g.symm i = (g i).symm := rfl
@[simp] lemma trans_eval (g : Gate A B) (h : Gate B C) (i : s.idx) :
    g.trans h i = (g i).trans (h i) := rfl
@[simp] lemma prod_eval (g : Gate A B) (h : Gate C D) (i : s.idx) :
    g.prod h i = Equiv.prodCongr (g i) (h i) := rfl
@[simp] lemma swap_eval (A B : Reg s) (i : s.idx) :
    swap A B i = Equiv.prodComm _ _ := rfl
@[simp] lemma assoc_eval (A B C : Reg s) (i : s.idx) :
    assoc A B C i = Equiv.prodAssoc _ _ _ := rfl
@[simp] lemma runit_eval (A : Reg s) (i : s.idx) :
    runit A i = Equiv.prodPUnit _ := rfl
@[simp] lemma inter_eval (A B C D : Reg s) (i : s.idx) :
    inter A B C D i = shuffle := rfl
@[simp] lemma ctrl_eval (f : ∀ i, A i → (B i ≃ C i)) (i : s.idx) :
    ctrl f i = ctrlProd (f i) := rfl
@[simp] lemma shear_eval (f : Value A B) (i : s.idx) :
    shear f i = ctrlProd (fun a => Equiv.addRight (f i a)) := rfl

end Gate

namespace Value

/-- Value of the whole register. -/
def id (A : Reg s) : Value A A := fun _ a => a

end Value

/-- Underlying value of a register homomorphism. -/
def RHom.val (f : RHom A B) : Value A B := fun i => f i

/-- Additive isomorphism as wiring. -/
def RIso.gate (f : RIso A B) : Gate A B := fun i => (f i).toEquiv

/-- Additive isomorphism as homomorphism. -/
def RIso.hom (f : RIso A B) : RHom A B := fun i => (f i).toAddMonoidHom

@[simp] lemma Value.id_apply (A : Reg s) (i : s.idx) (a : A i) : Value.id A i a = a := rfl

@[simp] lemma Gate.val_apply (g : Gate A B) (i : s.idx) :
    g.val i = (g i : A i → B i) := rfl

@[simp] lemma RHom.val_apply (f : RHom A B) (i : s.idx) :
    f.val i = (f i : A i → B i) := rfl

@[simp] lemma RIso.gate_apply (f : RIso A B) (i : s.idx) :
    f.gate i = (f i).toEquiv := rfl

@[simp] lemma RIso.hom_apply (f : RIso A B) (i : s.idx) :
    f.hom i = (f i).toAddMonoidHom := rfl

end OAI.NumberTheory.HeckeWeil.Ent
