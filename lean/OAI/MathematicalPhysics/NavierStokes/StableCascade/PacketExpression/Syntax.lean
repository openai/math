module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.MatrixPacketOperations
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDK.Tests
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.AsymptoticField.Tropical
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PacketExpression
open LocalizedVorticity Book SDK

/-! ## Books -/

/-- Page alphabet with dyadic addressing. -/
structure Alf where
  A : Type
  ft : Fintype A
  addr : Addr A

attribute [instance] Alf.ft Alf.addr

namespace Alf

instance : CoeSort Alf Type := ⟨A⟩

abbrev of (T : Type) [Fintype T] [Addr T] : Alf := ⟨T, inferInstance, inferInstance⟩

abbrev prod (A B : Alf) := of (A × B)
abbrev unit := of Unit

instance (A : Alf) : Nonempty A := ⟨bits.symm (fun _ => false)⟩

def size (A : Alf) : ℝ := Fintype.card A

theorem one_le_size (A : Alf) : 1 ≤ A.size := by
  unfold size
  exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := A))

@[simp] theorem size_prod (A B : Alf) : (A.prod B).size = A.size * B.size := by
  simp [size, prod, of]

@[simp] theorem size_unit : unit.size = 1 := by
  simp [size, unit, of]

end Alf

/-- Family of Books. -/
structure Fam where
  I : Type
  ft : Fintype I
  P : I → Alf

attribute [instance] Fam.ft

namespace Fam

abbrev of {I : Type} [Fintype I] (P : I → Alf) : Fam :=
  ⟨I, inferInstance, P⟩

abbrev zero := of Empty.elim
abbrev singleton (A : Alf) := of fun _ : Unit => A
abbrev sum (F G : Fam) := of (Sum.elim F.P G.P)
abbrev choice {I : Type} [Fintype I] (F : I → Fam) :=
  of fun i : (k : I) × (F k).I => (F i.1).P i.2

/-- Individual scalar slots. -/
abbrev Slot (F : Fam) := (i : F.I) × (F.P i).A

abbrev Pi (F : Fam) (X : Type*) := (i : F.I) → F.P i → X

/-- Real number of Books. -/
def count (F : Fam) : ℝ := Fintype.card F.I

/-- Page budget per Book. -/
def Fits (F : Fam) (R : ℝ) : Prop := ∀ i, (F.P i).size ≤ R

@[simp] theorem count_of {I : Type} [Fintype I] (A : I → Alf) :
    (of A).count = Fintype.card I := rfl

@[simp] theorem count_zero : zero.count = 0 := by simp [zero]

@[simp] theorem count_singleton (A : Alf) : (singleton A).count = 1 := by simp [singleton]

@[simp] theorem count_sum (F G : Fam) : (F.sum G).count = F.count + G.count := by
  rw [sum, count_of, Fintype.card_sum, Nat.cast_add]
  rfl

@[simp] theorem count_choice {I : Type} [Fintype I] (F : I → Fam) :
    (choice F).count = ∑ i, (F i).count := by
  rw [choice, count_of, Fintype.card_sigma, Nat.cast_sum]
  rfl

@[simp] theorem fits_zero {R} : zero.Fits R := fun i => Empty.elim i

@[simp] theorem fits_singleton {A : Alf} {R} :
    (singleton A).Fits R ↔ A.size ≤ R := ⟨(· ()), fun h _ => h⟩

@[simp] theorem fits_sum {F G : Fam} {R} :
    (F.sum G).Fits R ↔ F.Fits R ∧ G.Fits R := by
  refine ⟨fun h => ⟨fun b => h (.inl b), fun b => h (.inr b)⟩, fun ⟨hl, hr⟩ b => ?_⟩
  cases b
  · exact hl _
  · exact hr _

@[simp] theorem fits_choice {I : Type} [Fintype I] {F : I → Fam} {R} :
    (choice F).Fits R ↔ ∀ i, (F i).Fits R :=
  ⟨fun h i b => h ⟨i, b⟩, fun h b => h b.1 b.2⟩

theorem Fits.mono {F : Fam} {R S} (h : F.Fits R) (hrs : R ≤ S) :
    F.Fits S := fun b => (h b).trans hrs

end Fam

/-!
## Book layouts and semantic tags

A layout is `Laid` if it fits the cube of a given width
and the lower half of the allotted lanes, with each Book a rectangle
(respecting address structure). `Bundle` helps give semantic labels to
all the slots, so the same layout certificate can be used across
different packagings of payloads.
-/

section

/-- Family with semantic tags for slots. -/
structure Bundle (X : Type) extends Fam where
  slot : toFam.Slot ≃ X

variable {X Y : Type} {w n : ℕ}

namespace Bundle

abbrev id (F : Fam) : Bundle F.Slot := ⟨F, Equiv.refl _⟩
abbrev relabel (F : Bundle X) (e : X ≃ Y) : Bundle Y := ⟨_, F.slot.trans e⟩

abbrev zero : Bundle Empty :=
  ⟨Fam.zero, Equiv.equivOfIsEmpty _ _⟩

abbrev singleton (A : Alf) : Bundle A :=
  ⟨.singleton A, (Equiv.sigmaEquivProd Unit A).trans (Equiv.punitProd _)⟩

abbrev repeatBook (I : Type) [Fintype I] (A : Alf) : Bundle (I × A) :=
  ⟨Fam.of fun _ => A, Equiv.sigmaEquivProd I A⟩

abbrev sum (F : Bundle X) (G : Bundle Y) : Bundle (X ⊕ Y) :=
  ⟨F.toFam.sum G.toFam, (Equiv.sumSigmaDistrib _).trans (F.slot.sumCongr G.slot)⟩

abbrev choice {I : Type} [Fintype I] {X : I → Type} (F : (i : I) → Bundle (X i)) :
    Bundle (Sigma X) :=
  ⟨.choice fun i => (F i).toFam,
   (Equiv.sigmaAssoc (fun i b => ((F i).P b).A)).trans (.sigmaCongrRight fun i => (F i).slot)⟩

abbrev series (I : Type) [Fintype I] (F : Bundle X) : Bundle (I × X) :=
  (choice (fun _ : I => F)).relabel (.sigmaEquivProd _ _)

/-- Enumeration of one Book. -/
abbrev atPage (F : Bundle X) (b : F.I) (i : F.P b) : X := F.slot ⟨b, i⟩

/-- Rectangular placement of every Book. -/
def Rects (F : Bundle X) (L : X → Place) : Prop :=
  ∀ b, Rect (fun i => L (F.atPage b i))

theorem rects_singleton {A : Alf} {L : A → Place} :
    (singleton A).Rects L ↔ Rect L := ⟨(· ()), fun h _ => h⟩

theorem rects_sum {F : Bundle X} {G : Bundle Y} {L : X ⊕ Y → Place} :
    (F.sum G).Rects L ↔ F.Rects (L ∘ Sum.inl) ∧ G.Rects (L ∘ Sum.inr) := by
  refine ⟨fun h => ⟨fun b => h (.inl b), fun b => h (.inr b)⟩, fun ⟨hl, hr⟩ b => ?_⟩
  cases b
  · exact hl _
  · exact hr _

theorem rects_choice {I : Type} [Fintype I] {X : I → Type} {F : (i : I) → Bundle (X i)}
    {L : Sigma X → Place} :
    (choice F).Rects L ↔ ∀ i, (F i).Rects (L ∘ Sigma.mk i) :=
  ⟨fun h i b => h ⟨i, b⟩, fun h b => h b.1 b.2⟩

end Bundle

/-- Fits and has room for temporary lanes and scratch Books. -/
structure EnoughRoom (w n : ℕ) (L : X → Place) : Prop where
  inj : Function.Injective L
  fits x : (L x).Fits w n
  half x : 2 * (L x).lane < n

theorem EnoughRoom.comp {L : X → Place} {f : Y → X}
    (h : EnoughRoom w n L) (hf : Function.Injective f) : EnoughRoom w n (L ∘ f) :=
  ⟨h.inj.comp hf, fun _ => h.fits _, fun _ => h.half _⟩

/-- Layout certificate. -/
structure Bundled (w n : ℕ) (F : Bundle X) (L : X → Place) : Prop extends
    room : EnoughRoom w n L where
  rects : F.Rects L

abbrev Laid (w n : ℕ) (F : Fam) (L : F.Slot → Place) : Prop :=
  Bundled w n (.id F) L

theorem Bundled.laid {F : Bundle X} {L : X → Place} (h : Bundled w n F L) :
    Laid w n F.toFam (L ∘ F.slot) := ⟨h.room.comp F.slot.injective, h.rects⟩

theorem Bundle.Rects.regions {F : Bundle X} {L : X → Place}
    (h : F.Rects L) (hc : F.count ≤ n) :
    Regions n (Set.range L) := by
  let e := Fintype.equivFin F.I
  refine ⟨_, ?_, fun j => Set.range (L ∘ F.atPage (e.symm j)), ?_,
    fun j => ⟨_, _, _, h (e.symm j), rfl⟩⟩
  · unfold Fam.count at hc
    exact_mod_cast hc
  ext p
  rw [Set.mem_iUnion, e.symm.exists_congr_right (q := fun b => p ∈ Set.range (L ∘ F.atPage b))]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨b, i⟩, rfl⟩ := F.slot.surjective x
    exact ⟨b, i, rfl⟩
  · rintro ⟨b, i, rfl⟩
    exact ⟨_, rfl⟩

end

/-! ## Expressions and gain semantics -/

abbrev Value (F : Fam) := F.Pi ℂ

/-- Bits and signals. -/
structure Ctx where
  b : Fam
  s : Fam

abbrev Ctx.family (Γ : Ctx) := Γ.b.sum Γ.s

/-- Expressions over input context `Γ`, indexed by output alphabet.

* `mix`: binary linear combination (both real coefficients of magnitude between 0.1 and 2).
* `broad`: pull back (broadcast) by reading some address bits (see `Proj`).
* `mean`: average over a factor.
* `mul`: multiply a bit leaf by an expression.

Well-formedness conditions (in parentheses) imposed by `Fits`. -/
inductive Expr (Γ : Ctx) : Alf → Type 1 where
  | bit (i : Γ.b.I) : Expr Γ (Γ.b.P i)
  | src (i : Γ.s.I) : Expr Γ (Γ.s.P i)
  | mix {A} (a b : ℝ) (x y : Expr Γ A) : Expr Γ A
  | broad {A B : Alf} (f : B → A) (x : Expr Γ A) : Expr Γ B
  | mean {A B : Alf} (x : Expr Γ (A.prod B)) : Expr Γ A
  | mul (i : Γ.b.I) (x : Expr Γ (Γ.b.P i)) : Expr Γ (Γ.b.P i)

/-- Public gain table: all linear wires.

Public means no dependence on private bits or signals once
the environment, inlet profiles and supplied proxy are fixed. -/
@[ext]
structure Air (Γ : Ctx) where
  gmix {A : Alf} (a b : ℝ) (x y : Expr Γ A) (side : Bool) (j : A) : ℂ
  gbroad {A B : Alf} (f : B → A) (x : Expr Γ A) (j : B) : ℂ
  gmean {A B : Alf} (x : Expr Γ (A.prod B)) (i : A) (j : B) : ℂ

/-- Voice: bits, public gains and actual multipliers.

The multipliers `multi k x j` represent a slightly perturbed `bit k j`.
For fixed environment, inlet profiles and supplied proxy,
they may depend on the *entire* bit Book `k`, not just their own page,
and the syntax of the second operand. They don't get to inspect the
second operand's value (which might itself use that Book!). -/
@[ext]
structure Vox (Γ : Ctx) extends Air Γ where
  bit : Value Γ.b
  multi (k : Γ.b.I) (x : Expr Γ (Γ.b.P k)) (j : (Γ.b.P k)) : ℂ

variable {m : Mode} {F : Fam} {Γ : Ctx} {A B : Alf}

structure Air.Close (w : Air Γ) (ε : ℝ) : Prop where
  gmix {A : Alf} a b (x y : Expr Γ A) s j : ‖w.gmix a b x y s j - 1‖ ≤ ε
  gbroad {A B : Alf} (f : B → A) x j : ‖w.gbroad f x j - 1‖ ≤ ε
  gmean {A B : Alf} (x : Expr Γ (A.prod B)) i j : ‖w.gmean x i j - 1‖ ≤ ε

structure Vox.Close (v : Vox Γ) (ε : ℝ) : Prop extends air : v.toAir.Close ε where
  multi k x j : ‖v.multi k x j - v.bit k j‖ ≤ ε

namespace Expr

/-- Actual semantics, given voice and input signals. -/
def eval {A : Alf} : Expr Γ A → Vox Γ → Value Γ.s → (j : A) → ℂ
  | bit i, v, _, j => v.bit i j
  | src i, _, s, j => s i j
  | mix a b x y, v, s, j =>
      a * v.gmix a b x y false j * x.eval v s j +
      b * v.gmix a b x y true j * y.eval v s j
  | broad f x, v, s, j => v.gbroad f x j * x.eval v s (f j)
  | @mean _ _ B x, v, s, i =>
      (∑ j : B, v.gmean x i j * x.eval v s (i, j)) / (B.size : ℂ)
  | mul k x, v, s, j => v.multi k x j * x.eval v s j

/-! ### Static costs

Distinct subexpressions include leaves. They form DAG keys, suitable
for budgeting even at arbitrarily high fanout or depth.
-/

abbrev Key (Γ : Ctx) := (A : Alf) × Expr Γ A
abbrev key (x : Expr Γ A) : Key Γ := ⟨A, x⟩

open Classical in
def nodes {A : Alf} : Expr Γ A → Finset (Key Γ)
  | bit i => {(bit i).key}
  | src i => {(src i).key}
  | mix a b x y => insert (mix a b x y).key (x.nodes ∪ y.nodes)
  | broad f x => insert ((broad (B := A) f x).key) x.nodes
  | mean x => insert (mean x).key x.nodes
  | mul k x => insert (mul k x).key x.nodes

/-- Node count (bit references in mul are like coefficients: not counted as nodes). -/
def cost (x : Expr Γ A) : ℝ := x.nodes.card

def Valid : Expr Γ A → Prop
  | mix a b _ _ => Setting a ∧ Setting b
  | broad f _ => Proj f
  | _ => True

/-- Page budget and valid operations. -/
def Fits (x : Expr Γ A) (R : ℝ) : Prop :=
  ∀ e ∈ x.nodes, e.1.size ≤ R ∧ e.2.Valid

theorem key_mem (x : Expr Γ A) : x.key ∈ x.nodes := by
  classical
  cases x <;> simp [nodes]

section

variable {x y : Expr Γ A} {R S : ℝ}

theorem Fits.size (h : x.Fits R) : A.size ≤ R := (h _ x.key_mem).1
theorem Fits.mono (hrs : R ≤ S) (h : x.Fits R) : x.Fits S :=
  fun e he => ⟨(h e he).1.trans hrs, (h e he).2⟩

theorem Fits.bit {i : Γ.b.I} (hi : (Γ.b.P i).size ≤ R) : (bit i).Fits R := by
  simp only [Fits, nodes, Finset.mem_singleton, forall_eq]
  exact ⟨hi, trivial⟩

theorem Fits.src {i : Γ.s.I} (hi : (Γ.s.P i).size ≤ R) : (src i).Fits R := by
  simp only [Fits, nodes, Finset.mem_singleton, forall_eq]
  exact ⟨hi, trivial⟩

theorem Fits.mix {a b : ℝ} (ha : Setting a) (hb : Setting b)
    (hx : x.Fits R) (hy : y.Fits R) : (mix a b x y).Fits R := by
  classical
  rw [Fits, nodes, Finset.forall_mem_insert, Finset.forall_mem_union]
  exact ⟨⟨hx.size, ha, hb⟩, hx, hy⟩

theorem Fits.broad {f : B → A} (hr : B.size ≤ R) (hf : Proj f)
    (hx : x.Fits R) : (broad (B := B) f x).Fits R := by
  classical
  rw [Fits, nodes, Finset.forall_mem_insert]
  exact ⟨⟨hr, hf⟩, hx⟩

theorem Fits.mean {x : Expr Γ (A.prod B)} (hx : x.Fits R) : x.mean.Fits R := by
  classical
  rw [Fits, nodes, Finset.forall_mem_insert]
  have : A.size ≤ (A.prod B).size := by
    rw [Alf.size_prod]
    exact le_mul_of_one_le_right (zero_le_one.trans A.one_le_size) B.one_le_size
  exact ⟨⟨this.trans hx.size, trivial⟩, hx⟩

theorem Fits.mul {k : Γ.b.I} {x : Expr Γ (Γ.b.P k)}
    (hx : x.Fits R) : (mul k x).Fits R := by
  classical
  rw [Fits, nodes, Finset.forall_mem_insert]
  exact ⟨⟨hx.size, trivial⟩, hx⟩

@[simp] theorem cost_bit (i : Γ.b.I) : (bit i).cost = 1 := by simp [cost, nodes]
@[simp] theorem cost_src (i : Γ.s.I) : (src i).cost = 1 := by simp [cost, nodes]

theorem cost_mix (a b) (x y : Expr Γ A) : (mix a b x y).cost ≤ x.cost + y.cost + 1 := by
  classical
  rw [cost, nodes, cost, cost]
  norm_cast
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)

theorem cost_mix_self (a b) (x : Expr Γ A) : (mix a b x x).cost ≤ x.cost + 1 := by
  classical
  rw [cost, nodes, cost, Finset.union_idempotent]
  norm_cast
  exact Finset.card_insert_le ..

theorem cost_broad (f : B → A) (x : Expr Γ A) : (broad (B := B) f x).cost ≤ x.cost + 1 := by
  classical
  rw [cost, nodes, cost]
  norm_cast
  exact Finset.card_insert_le ..

theorem cost_mean (x : Expr Γ (A.prod B)) : x.mean.cost ≤ x.cost + 1 := by
  classical
  rw [cost, nodes, cost]
  norm_cast
  exact Finset.card_insert_le ..

theorem cost_mul (k : Γ.b.I) (x : Expr Γ (Γ.b.P k)) :
    (mul k x).cost ≤ x.cost + 1 := by
  classical
  rw [cost, nodes, cost]
  norm_cast
  exact Finset.card_insert_le ..

end

end Expr

/-! ## Reality and holomorphy tests -/

def TestValue (m : Mode) (v : ℂ → Value F) : Prop :=
  ∀ i j, Test m fun z => v z i j

structure TestAir (m : Mode) (w : ℂ → Air Γ) : Prop where
  gmix {A : Alf} a b (x y : Expr Γ A) s j : Test m fun z => (w z).gmix a b x y s j
  gbroad {A B : Alf} (f : B → A) x j : Test m fun z => (w z).gbroad f x j
  gmean {A B : Alf} (x : Expr Γ (A.prod B)) i j : Test m fun z => (w z).gmean x i j

structure TestVox (m : Mode) (v : ℂ → Vox Γ) : Prop
    extends air : TestAir m (fun z => (v z).toAir) where
  bit : TestValue m (fun z => (v z).bit)
  multi k x j : Test m fun z => (v z).multi k x j

namespace Expr

theorem test_eval {v : ℂ → Vox Γ} {s : ℂ → Value Γ.s}
    (hv : TestVox m v) (hs : TestValue m s) (x : Expr Γ A) :
    ∀ j, Test m fun z => x.eval (v z) (s z) j := by
  induction x with
  | bit i => simpa only [eval] using hv.bit i
  | src i => simpa only [eval] using hs i
  | mix a b x y ihx ihy =>
    intro j
    simp only [eval]
    exact (((Test.real _).mul (hv.gmix ..)).mul (ihx j)).add
      (((Test.real _).mul (hv.gmix ..)).mul (ihy j))
  | broad f x ih =>
    intro j
    simp only [eval]
    exact (hv.gbroad ..).mul (ih _)
  | mean x ih =>
    intro i
    simp only [eval]
    apply Test.div_real
    exact Test.sum _ fun j _ => (hv.gmean x i j).mul (ih (i, j))
  | mul k x ih =>
    intro j
    simp only [eval]
    exact (hv.multi ..).mul (ih _)

end Expr

/-!
## Error lemmas for scalar gain arithmetic

`open scoped PacketExpression.PayErrors` adds some rules to `pay` (for complex
numbers) so one can directly estimate e.g.
`‖x*y + z - (x₀*y₀ + z₀)‖`. Intended for loose-tolerance calculations
on small expressions. Uses the first arguments from the actual and
second arguments from the reference expression in the bound for
products, and reverse triangle bounds go both ways regardless of
order. Try to align expression trees in error norms; `‖x*y-1‖` works too.
-/

section

variable {x y x₀ y₀ : ℂ} {X Y dx dy : ℝ}

theorem norm_close (hx : ‖x - x₀‖ ≤ dx) (hx₀ : ‖x₀‖ ≤ X) : ‖x‖ ≤ X + dx := by
  rw [add_comm]
  exact (norm_le_norm_sub_add ..).trans (add_le_add hx hx₀)

/-- Perturbation of products. -/
theorem mul_err (hx : ‖x - x₀‖ ≤ dx) (hy : ‖y - y₀‖ ≤ dy)
    (hx' : ‖x‖ ≤ X) (hy' : ‖y₀‖ ≤ Y) :
    ‖x * y - x₀ * y₀‖ ≤ X * dy + dx * Y := by
  rw [show x * y - x₀ * y₀ = x * (y - y₀) + (x - x₀) * y₀ by ring]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul]
  exact add_le_add
    (mul_le_mul hx' hy (norm_nonneg _) ((norm_nonneg _).trans hx'))
    (mul_le_mul hx hy' (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem near_mul (hx : ‖x - 1‖ ≤ dx) (hy : ‖y - 1‖ ≤ dy) (hx1 : dx ≤ 1) :
    ‖x * y - 1‖ ≤ dx + 2 * dy := by
  have h : ‖x‖ ≤ 2 := (norm_close hx norm_one.le).trans (by linarith only [hx1])
  rw [add_comm]
  simpa only [one_mul, mul_one] using mul_err hx hy h norm_one.le

namespace PayErrors
open Trop
variable (x y x₀ y₀ : ℂ)

private theorem twice {a b c : ℝ} (h : a ≤ b + c) :
    a ≤ 2 * b ∨ a ≤ 2 * c :=
  (Pay.sum b c).1.imp h.trans h.trans

@[scoped trop_rule pay]
theorem mul : Trigger ‖x * y - x₀ * y₀‖
    (‖x * y - x₀ * y₀‖ ≤ 2 * (‖x‖ * ‖y - y₀‖) ∨
     ‖x * y - x₀ * y₀‖ ≤ 2 * (‖x - x₀‖ * ‖y₀‖)) :=
  twice (mul_err le_rfl le_rfl le_rfl le_rfl)

@[scoped trop_rule pay]
theorem mulOne : Trigger ‖x * y - 1‖
    (‖x * y - 1‖ ≤ 2 * (‖x‖ * ‖y - 1‖) ∨
     ‖x * y - 1‖ ≤ 2 * ‖x - 1‖) := by
  simpa using mul x y 1 1

@[scoped trop_rule pay]
theorem add : Trigger ‖x + y - (x₀ + y₀)‖
    (‖x + y - (x₀ + y₀)‖ ≤ 2 * ‖x - x₀‖ ∨
     ‖x + y - (x₀ + y₀)‖ ≤ 2 * ‖y - y₀‖) := by
  rw [add_sub_add_comm]
  exact twice (norm_add_le ..)

@[scoped trop_rule pay]
theorem same : ‖x - x‖ = 0 := by simp

@[scoped trop_rule pay]
theorem reverse : Trigger ‖x - y‖
    ((‖x‖ ≤ 2 * ‖y‖ ∨ ‖x‖ ≤ 2 * ‖x - y‖) ∧
     (‖y‖ ≤ 2 * ‖x‖ ∨ ‖y‖ ≤ 2 * ‖x - y‖)) :=
  ⟨twice (norm_close le_rfl le_rfl), twice (norm_close (norm_sub_rev ..).le le_rfl)⟩

end PayErrors

theorem mul_err_left (x y y₀ : ℂ) :
    ‖x * y - y₀‖ ≤ ‖x‖ * ‖y - y₀‖ + ‖x - 1‖ * ‖y₀‖ := by
  simpa using mul_err (x := x) (y := y) (x₀ := 1) (y₀ := y₀)
    le_rfl le_rfl le_rfl le_rfl

end

/-! ## Programs for linear operations -/

namespace Expr

/-- Spec for `y` with public gains `g`: scale `x` by `a`, with overhead `K`. -/
structure IsGain (x : Expr Γ A) (a K : ℝ)
    (y : Expr Γ A) (g : Air Γ → A → ℂ) : Prop where
  fits {R} : x.Fits R → y.Fits R
  cost : y.cost ≤ x.cost + K
  eval (v : Vox Γ) s j : y.eval v s j = a * g v.toAir j * x.eval v s j
  close {ε : ℝ} {w : Air Γ} : w.Close ε → 0 ≤ ε → K * ε ≤ 1 / 2 →
    ∀ j, ‖g w j - 1‖ ≤ K * ε * 2
  test {m : Mode} {w : ℂ → Air Γ} : TestAir m w → ∀ j, Test m fun z => g (w z) j

private theorem near_avg {x y : ℂ} {ε : ℝ} (hx : ‖x - 1‖ ≤ ε) (hy : ‖y - 1‖ ≤ ε) :
    ‖(x + y) / 2 - 1‖ ≤ ε := by
  rw [show (x + y) / 2 - 1 = ((x - 1) + (y - 1)) / 2 by ring, norm_div, Complex.norm_ofNat]
  linarith only [hx, hy, norm_add_le (x - 1) (y - 1)]

private theorem gain_more {x : Expr Γ A} {a n : ℝ}
    (b d : ℝ) (hd : Setting d) (hab : a = (d + d) * b)
    (ih : ∃ y g, IsGain x b n y g) :
    ∃ z g', IsGain x a (n + 1) z g' := by
  -- Mix with itself: multiply by d+d up to a factor (average of gains).
  obtain ⟨y, g, h⟩ := ih
  refine ⟨mix d d y y,
    fun w j => g w j * ((w.gmix d d y y false j + w.gmix d d y y true j) / 2),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hx => .mix hd hd (h.fits hx) (h.fits hx)
  · linarith only [h.cost, cost_mix_self d d y]
  · intro v s j
    rw [hab, eval, h.eval, Complex.ofReal_mul, Complex.ofReal_add]
    ring
  · intro ε w hw hε hs j
    have hs' : n * ε ≤ 1 / 2 := by linarith only [hs, hε]
    refine (near_mul (h.close hw hε hs' j)
      (near_avg (hw.gmix ..) (hw.gmix ..)) (by linarith only [hs'])).trans ?_
    exact le_of_eq (by ring)
  · intro m w hw j
    apply (h.test hw j).mul
    simpa using ((hw.gmix d d y y false j).add (hw.gmix d d y y true j)).div_real 2

/-- Gain by any intentional factor of moderate magnitude and either sign. -/
theorem gain (x : Expr Γ A) (a : ℝ) (K : ℕ) (hl : (2 ^ K)⁻¹ ≤ |a|) (hu : |a| ≤ 2 ^ K) :
    ∃ y g, IsGain x a (K + 1) y g := by
  -- Induct with slightly wider range; make base include the interval [1/2,2].
  suffices ∀ n : ℕ, ∀ c : ℝ, (2 ^ n)⁻¹ / 2 ≤ |c| → |c| ≤ 2 ^ n * 2 →
      ∃ y g, IsGain x c (n + 1) y g from
    this K a (by linarith only [hl, abs_nonneg a]) (by linarith only [hu, abs_nonneg a])
  intro n
  induction n with
  | zero =>
    intro c hl hu
    norm_num at hl hu
    rw [Nat.cast_zero]
    apply gain_more 1 (c / 2) _ (by ring)
    · exact ⟨x, fun _ _ => 1, fun h => h, by simp, by simp, by simp,
        fun _ _ => Test.one⟩
    · unfold Setting
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      constructor <;> linarith only [hl, hu]
  | succ n ih =>
    intro c hl hu
    rw [Nat.cast_succ]
    have h : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rcases le_total |c| 1 with hc | hc
    · apply gain_more (2 * c) (1 / 4) (by constructor <;> norm_num) (by ring)
      rw [pow_succ, mul_inv] at hl
      apply ih <;> rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] <;>
        linarith only [hl, hc, h]
    · apply gain_more (c / 2) 1 (by constructor <;> norm_num) (by ring)
      rw [pow_succ] at hu
      apply ih <;> rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] <;>
        linarith only [inv_le_one_of_one_le₀ h, hu, hc]

variable {I : Type*}

/-- Spec for `y` with public gains `g`: sum `x` over `t`. -/
structure IsSum (x : I → Expr Γ A) (t : Finset I)
    (y : Expr Γ A) (g : Air Γ → I → A → ℂ) : Prop where
  fits {R} : (∀ i, (x i).Fits R) → y.Fits R
  cost : y.cost ≤ ∑ i ∈ t, (x i).cost + t.card
  eval (v : Vox Γ) s j : y.eval v s j = ∑ i ∈ t, g v.toAir i j * (x i).eval v s j
  close {ε : ℝ} {w : Air Γ} : w.Close ε → 0 ≤ ε → t.card * ε ≤ 1 / 2 →
    ∀ i j, ‖g w i j - 1‖ ≤ t.card * ε * 2
  test {m : Mode} {w : ℂ → Air Γ} : TestAir m w → ∀ i j, Test m fun z => g (w z) i j

/-- Sum with near-unit public gains per path. -/
theorem sum (x : I → Expr Γ A) (t : Finset I) (ht : t.Nonempty) :
    ∃ y g, IsSum x t y g := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton i =>
    refine ⟨x i, fun _ _ _ => 1, fun h => h i, by simp, by simp, ?_, fun _ _ _ => Test.one⟩
    intro ε w hw hε hs i j
    rw [sub_self, norm_zero]
    positivity
  | cons i t hi ht ih =>
    obtain ⟨y, g, h⟩ := ih
    refine ⟨mix 1 1 (x i) y, fun w k j =>
      if k = i then w.gmix 1 1 (x i) y false j
      else g w k j * w.gmix 1 1 (x i) y true j,
      ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : Setting 1 := by constructor <;> norm_num
      exact fun _ hx => .mix h1 h1 (hx i) (h.fits hx)
    · rw [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith only [h.cost, cost_mix 1 1 (x i) y]
    · intro v s j
      rw [eval, h.eval, Complex.ofReal_one, one_mul, one_mul, Finset.mul_sum,
        Finset.sum_cons, ite_eq_left rfl]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_)
      have : k ≠ i := ne_of_mem_of_not_mem hk hi
      rw [ite_eq_right this]
      ring
    · intro ε w hw hε hs k j
      rw [Finset.card_cons, Nat.cast_add, Nat.cast_one] at hs ⊢
      have hs' : t.card * ε ≤ 1 / 2 := by linarith only [hs, hε]
      split
      · refine (hw.gmix ..).trans ?_
        have : 0 ≤ t.card * ε := by positivity
        linarith only [this, hε]
      · refine (near_mul (h.close hw hε hs' k j)
          (hw.gmix ..) (by linarith only [hs'])).trans ?_
        exact le_of_eq (by ring)
    · intro m w hw k j
      by_cases he : k = i
      · simp_rw [ite_eq_left he]
        exact hw.gmix ..
      · simp_rw [ite_eq_right he]
        exact (h.test hw k j).mul (hw.gmix ..)

end Expr
end StableCascade.PacketExpression

end

end OAI.MathematicalPhysics.NavierStokes
