module

public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.EReal.Operations

/-!
# Probes: a sup-complete language for prices of simultaneous measurements

This is an organizational change to Paper 1 Part IV. For a fixed price
system / supporting evaluation and a finite alphabet `L`, we will price
arbitrary arrays of experiments with labels in `L`. At the level of finite
experiments (`D.Fam L`), one specifies a common layout and, for each label,
tensor entries in that layout. Price is taken **after summing** the tensors
over labels; to test a family in context, multiply label-wise by a background
family before summing.

We need to characterize experiments only behaviorally: a robust order or
equality tests all backgrounds (including label dependence), but forgets e.g.
the number of legs. Further, arbitrary suprema of price behaviors are useful
to capture limiting experiments and in particular suprema over finite caps.
These generalized experiments are called probes (`Probe D L`); one advantage
of taking arbitrary suprema rather than only metric completion is not needing
convergence rates to define an object. Despite this, probes may still be
composed and compared on the nose. For instance, free duplication of an
experiment is just idempotence.

Here we isolate the bare formal laws (`ProbeData`) needed for these definitions
and basic results. We obtain a commutative unital quantale per alphabet, with
sup-preserving pushforward and pullback along functions, satisfying projection
formula, base change, etc.
-/

-- Most operations are left abstract (not exposed); use lemmas to rewrite.
public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

universe u

/-- A pullback square of functions. -/
structure Cartesian {I J K L : Type*} (a : I → J) (b : I → K) (f : J → L)
    (g : K → L) : Prop where
  comm (i : I) : f (a i) = g (b i)
  lift (j k) : f j = g k → ∃! i, a i = j ∧ b i = k

/-- Raw data for probes, including identities. Think of `Fam L` as labeled tensors with a
common layout, `price` as price after summing over labels, `mul` as entrywise tensor product,
`one` as the constant scalar one, `push` as summing on fibers, and `pull` as reindexing. -/
structure ProbeData where
  Fam (L : Type) [Finite L] : Type u
  price {L : Type} [Finite L] : Fam L → EReal
  mul {L : Type} [Finite L] : Fam L → Fam L → Fam L
  one {L : Type} [Finite L] : Fam L
  pull {L M : Type} [Finite L] [Finite M] : (L → M) → Fam M → Fam L
  push {L M : Type} [Finite L] [Finite M] : (L → M) → Fam L → Fam M
  price_one_mul {L : Type} [Finite L] (x : Fam L) :
    price (mul one x) = price x
  price_comm {L : Type} [Finite L] (x y : Fam L) :
    price (mul x y) = price (mul y x)
  price_assoc {L : Type} [Finite L] (x y z : Fam L) :
    price (mul (mul x y) z) = price (mul x (mul y z))
  pair_comm {L : Type} [Finite L] (x y z : Fam L) :
    price (mul (mul x y) z) = price (mul (mul y x) z)
  pair_assoc {L : Type} [Finite L] (x y z w : Fam L) :
    price (mul (mul (mul x y) z) w) = price (mul (mul x (mul y z)) w)
  adjoint {L M : Type} [Finite L] [Finite M] (f : L → M) (x : Fam L) (y : Fam M) :
    price (mul (push f x) y) = price (mul x (pull f y))
  pull_id {L : Type} [Finite L] (x : Fam L) : pull id x = x
  pull_comp {L M N : Type} [Finite L] [Finite M] [Finite N] (f : L → M) (g : M → N) (x : Fam N) :
    pull (g ∘ f) x = pull f (pull g x)
  pull_one {L M : Type} [Finite L] [Finite M] (f : L → M) : pull f one = one
  pull_mul {L M : Type} [Finite L] [Finite M] (f : L → M) (x y : Fam M) :
    pull f (mul x y) = mul (pull f x) (pull f y)
  base_change {I J K L : Type} [Finite I] [Finite J] [Finite K] [Finite L]
      {a : I → J} {b : I → K} {f : J → L} {g : K → L} :
    Cartesian a b f g → ∀ x, pull g (push f x) = push b (pull a x)
  price_empty {L : Type} [Finite L] [IsEmpty L] (x : Fam L) : price x = ⊥
  price_unit_one : price (L := Unit) one = 0
  price_unit_mul (x y : Fam Unit) : price (mul x y) = price x + price y
  price_real (r : ℝ) : ∃ x : Fam Unit, price x = (r : EReal)

/-- A probe is a function on backgrounds expressible as a supremum
of raw probes. Use `Probe.atom` and suprema as constructors, and
`Probe.induction` to reduce statements to raw probes. -/
structure Probe (D : ProbeData.{u}) (L : Type) [Finite L] where
  eval : D.Fam L → EReal
  generated (g : D.Fam L → EReal) :
    (∀ a, (fun b => D.price (D.mul a b)) ≤ eval →
        (fun b => D.price (D.mul a b)) ≤ g) → eval ≤ g

namespace Probe

variable {D : ProbeData.{u}} {I J K L M N : Type}
variable [Finite I] [Finite J] [Finite K] [Finite L] [Finite M] [Finite N]
variable {ι : Sort*}

/-- Raw probe. -/
def atom (a : D.Fam L) : Probe D L where
  eval b := D.price (D.mul a b)
  generated _ h := h a le_rfl

theorem eval_atom (a b : D.Fam L) : (atom a).eval b = D.price (D.mul a b) := by rfl

@[ext]
theorem ext {x y : Probe D L} (h : ∀ a, x.eval a = y.eval a) : x = y := by
  cases x; cases y; congr; exact funext h

-- Intermediate instances local to avoid diamonds from unexposed definitions.
section
private local instance : PartialOrder (Probe D L) :=
  .lift eval fun _ _ h => ext (congrFun h)

private local instance : SupSet (Probe D L) where
  sSup s := {
    eval := ⨆ x ∈ s, eval x
    generated := by
      intro _ h
      refine iSup₂_le fun x hx => x.generated _ fun a ha => ?_
      exact h a (ha.trans <| le_iSup₂_of_le x hx le_rfl)
  }

@[no_expose] instance : CompleteLattice (Probe D L) :=
  completeLatticeOfSup _ fun s => by
    change (∀ ⦃x⦄, x ∈ s → eval x ≤ ⨆ y ∈ s, eval y) ∧
      ∀ ⦃z⦄, _ → (⨆ y ∈ s, eval y) ≤ eval z
    exact ⟨fun x hx => le_iSup₂_of_le x hx le_rfl,
      fun z hz => iSup₂_le fun _ hx => hz hx⟩
end

theorem le_iff {x y : Probe D L} : x ≤ y ↔ ∀ a, x.eval a ≤ y.eval a := Iff.rfl

@[gcongr]
theorem eval_mono {x y : Probe D L} (h : x ≤ y) (a) : x.eval a ≤ y.eval a := h a

theorem eval_sSup (s : Set (Probe D L)) (a) :
    (sSup s).eval a = ⨆ x ∈ s, x.eval a := by
  change (⨆ x ∈ s, eval x) a = _
  simp

@[simp]
theorem eval_iSup (x : ι → Probe D L) (a) :
    (⨆ i, x i).eval a = ⨆ i, (x i).eval a := by
  rw [iSup, eval_sSup, iSup_range]

@[simp]
theorem eval_bot (a : D.Fam L) : (⊥ : Probe D L).eval a = ⊥ := by
  rw [← sSup_empty, eval_sSup]
  simp

@[simp]
theorem eval_sup (x y : Probe D L) (a) : (x ⊔ y).eval a = x.eval a ⊔ y.eval a := by
  rw [← sSup_pair, eval_sSup, iSup_pair]

theorem iSup_atoms (x : Probe D L) :
    (⨆ a : {a // atom a ≤ x}, atom a.val) = x :=
  le_antisymm (iSup_le fun a => a.property)
    (x.generated _ fun a ha =>
      show atom a ≤ ⨆ a : {a // atom a ≤ x}, atom a.val from le_iSup_of_le ⟨a, ha⟩ le_rfl)

/-- To prove a property of probes it suffices that it hold on raw probes and be
preserved by suprema. Use `induction x using Probe.induction`. -/
@[elab_as_elim]
theorem induction {motive : Probe D L → Prop} (x : Probe D L)
    (atom : ∀ a, motive (atom a))
    (iSup : ∀ {ι : Type u} (f : ι → Probe D L),
      (∀ i, motive (f i)) → motive (⨆ i, f i)) : motive x := by
  rw [← iSup_atoms x]
  exact iSup _ fun _ => atom _

/-- Price of a probe on its own (no background). -/
def price (x : Probe D L) : EReal := x.eval D.one

theorem price_eq (x : Probe D L) : x.price = x.eval D.one := by rfl

@[gcongr]
theorem price_mono {x y : Probe D L} (h : x ≤ y) : x.price ≤ y.price :=
  eval_mono h D.one

@[simp]
theorem price_iSup (x : ι → Probe D L) : (⨆ i, x i).price = ⨆ i, (x i).price :=
  eval_iSup _ D.one

@[simp] theorem price_bot : (⊥ : Probe D L).price = ⊥ := eval_bot _

@[simp]
theorem price_sup (x y : Probe D L) : (x ⊔ y).price = x.price ⊔ y.price :=
  eval_sup x y D.one

@[simp]
theorem price_atom (a : D.Fam L) : (atom a).price = D.price a := by
  rw [price_eq, eval_atom, D.price_comm, D.price_one_mul]

private theorem transported (f : D.Fam L → D.Fam M) (g : D.Fam M → D.Fam L)
    (adj : ∀ a b, (atom (f a)).eval b = (atom a).eval (g b)) (x : Probe D L) :
    ∃ y : Probe D M, ∀ b, y.eval b = x.eval (g b) := by
  induction x using induction with
  | atom a => exact ⟨_, adj a⟩
  | iSup x ih =>
    choose y hy using ih
    exact ⟨⨆ i, y i, fun b => by simp [hy]⟩

/-- Contravariant reindexing. -/
def pull (f : L → M) (x : Probe D M) : Probe D L :=
  (transported (D.pull f) (D.push f) (by
    intro a b
    rw [eval_atom, eval_atom, D.price_comm, ← D.adjoint, D.price_comm]) x).choose

theorem eval_pull (f : L → M) (x : Probe D M) (a) :
    (pull f x).eval a = x.eval (D.push f a) :=
  Exists.choose_spec (p := fun y => ∀ a, eval y a = x.eval (D.push f a)) _ a

/-- Covariant sum on fibers. -/
def push (f : L → M) (x : Probe D L) : Probe D M :=
  (transported (D.push f) (D.pull f) (D.adjoint f) x).choose

theorem eval_push (f : L → M) (x : Probe D L) (a) :
    (push f x).eval a = x.eval (D.pull f a) :=
  (transported (D.push f) (D.pull f) (D.adjoint f) x).choose_spec a

theorem push_atom (f : L → M) (a : D.Fam L) :
    push f (atom a) = atom (D.push f a) :=
  ext fun b => (eval_push ..).trans (D.adjoint f a b).symm

theorem pull_atom (f : L → M) (a : D.Fam M) :
    pull f (atom a) = atom (D.pull f a) := by
  apply ext
  intro b
  rw [eval_pull, eval_atom, eval_atom, D.price_comm, D.adjoint, D.price_comm]

@[gcongr]
theorem push_mono (f : L → M) {x y : Probe D L} (h : x ≤ y) :
    push f x ≤ push f y :=
  fun _ => by rw [eval_push, eval_push]; exact h _

@[simp]
theorem push_iSup (f : L → M) (x : ι → Probe D L) :
    push f (⨆ i, x i) = ⨆ i, push f (x i) := ext fun _ => by simp [eval_push]

@[simp]
theorem push_bot (f : L → M) : push (D := D) f ⊥ = ⊥ :=
  ext fun _ => by simp [eval_push]

@[simp]
theorem push_sup (f : L → M) (x y : Probe D L) :
    push f (x ⊔ y) = push f x ⊔ push f y :=
  ext fun _ => by simp [eval_push]

@[gcongr]
theorem pull_mono (f : L → M) {x y : Probe D M} (h : x ≤ y) :
    pull f x ≤ pull f y :=
  fun _ => by rw [eval_pull, eval_pull]; exact h _

@[simp]
theorem pull_iSup (f : L → M) (x : ι → Probe D M) :
    pull f (⨆ i, x i) = ⨆ i, pull f (x i) := ext fun _ => by simp [eval_pull]

@[simp]
theorem pull_bot (f : L → M) : pull (D := D) f ⊥ = ⊥ :=
  ext fun _ => by simp [eval_pull]

@[simp]
theorem pull_sup (f : L → M) (x y : Probe D M) :
    pull f (x ⊔ y) = pull f x ⊔ pull f y :=
  ext fun _ => by simp [eval_pull]

@[simp]
theorem push_id (x : Probe D L) : push id x = x :=
  ext fun _ => by rw [eval_push, D.pull_id]

theorem push_comp (f : L → M) (g : M → N) (x : Probe D L) :
    push (g ∘ f) x = push g (push f x) :=
  ext fun _ => by rw [eval_push, eval_push, eval_push, D.pull_comp]

@[simp]
theorem price_push (f : L → M) (x : Probe D L) : (push f x).price = x.price := by
  rw [price_eq, eval_push, D.pull_one, price_eq]

@[simp]
theorem pull_id (x : Probe D L) : pull id x = x := by
  induction x using induction with
  | atom => rw [pull_atom, D.pull_id]
  | iSup _ ih => simp_rw [pull_iSup, ih]

theorem pull_comp (f : L → M) (g : M → N) (x : Probe D N) :
    pull (g ∘ f) x = pull f (pull g x) := by
  induction x using induction with
  | atom => simp_rw [pull_atom, D.pull_comp]
  | iSup _ ih => simp_rw [pull_iSup, ih]

theorem base_change {a : I → J} {b : I → K} {f : J → L} {g : K → L}
    (h : Cartesian a b f g) (x : Probe D J) :
    pull g (push f x) = push b (pull a x) := by
  induction x using induction with
  | atom => rw [push_atom, pull_atom, pull_atom, push_atom, D.base_change h]
  | iSup _ ih => simp [ih]

@[no_expose] instance : One (Probe D L) := ⟨atom D.one⟩

@[simp]
theorem atom_one : atom D.one = (1 : Probe D L) := by rfl

private def mulRaw (x : Probe D L) (a : D.Fam L) : Probe D L :=
  (transported (D.mul · a) (D.mul a) (fun b => D.price_assoc b a) x).choose

private theorem eval_mulRaw (x : Probe D L) (a b : D.Fam L) :
    (mulRaw x a).eval b = x.eval (D.mul a b) :=
  (transported (D.mul · a) (D.mul a) (fun b => D.price_assoc b a) x).choose_spec b

private theorem atom_mulRaw (a b : D.Fam L) :
    mulRaw (atom a) b = atom (D.mul a b) :=
  ext fun _ => by rw [eval_mulRaw, eval_atom, eval_atom, D.price_assoc]

private theorem iSup_mulRaw (x : ι → Probe D L) (a) :
    mulRaw (⨆ i, x i) a = ⨆ i, mulRaw (x i) a :=
  ext fun _ => by simp [eval_mulRaw]

@[no_expose]
instance : Mul (Probe D L) :=
  ⟨fun x y => ⨆ b : {b // atom b ≤ y}, mulRaw x b.val⟩

private theorem mul_def (x y : Probe D L) :
    x * y = ⨆ b : {b // atom b ≤ y}, mulRaw x b.val := rfl

@[simp]
theorem iSup_mul (x : ι → Probe D L) (y : Probe D L) :
    (⨆ i, x i) * y = ⨆ i, x i * y := by
  simp_rw [mul_def, iSup_mulRaw]; exact iSup_comm

private theorem atom_mul (a : D.Fam L) (y : Probe D L) :
    atom a * y = mulRaw y a := by
  rw [mul_def]
  conv_rhs => rw [← iSup_atoms y, iSup_mulRaw]
  simp_rw [atom_mulRaw]
  exact iSup_congr fun b => ext (D.pair_comm a b.val)

private theorem mul_comm_aux (x y : Probe D L) : x * y = y * x := by
  rw [mul_def y x]
  conv_lhs => rw [← iSup_atoms x, iSup_mul]
  simp_rw [atom_mul]

theorem eval_mul_atom (x : Probe D L) (a b) :
    (x * atom a).eval b = x.eval (D.mul a b) := by
  rw [mul_comm_aux, atom_mul, eval_mulRaw]

theorem atom_mul_atom (a b : D.Fam L) :
    atom a * atom b = atom (D.mul a b) := by
  rw [mul_comm_aux, atom_mul, atom_mulRaw]

@[simp]
theorem mul_iSup (x : Probe D L) (y : ι → Probe D L) :
    x * (⨆ i, y i) = ⨆ i, x * y i := by
  rw [mul_comm_aux, iSup_mul]; exact iSup_congr fun _ => mul_comm_aux ..

private theorem one_mul_aux (x : Probe D L) : 1 * x = x := by
  induction x using induction with
  | atom =>
    rw [← atom_one, atom_mul_atom]
    exact ext fun _ => (D.price_assoc ..).trans (D.price_one_mul _)
  | iSup _ ih => simp_rw [mul_iSup, ih]

instance : CommMonoid (Probe D L) where
  mul_comm := by exact mul_comm_aux
  one_mul := by exact one_mul_aux
  mul_one x := by exact (mul_comm_aux ..).trans (one_mul_aux x)
  mul_assoc x y z := by
    induction x using induction with
    | iSup _ ih => simp_rw [iSup_mul, ih]
    | atom a =>
    induction y using induction with
    | iSup _ ih => simp [ih]
    | atom b =>
    induction z using induction with
    | iSup _ ih => simp [ih]
    | atom c =>
      simp_rw [atom_mul_atom]
      exact ext (D.pair_assoc a b c)

instance : IsQuantale (Probe D L) where
  mul_sSup_distrib x s := by rw [sSup_eq_iSup]; simp
  sSup_mul_distrib s x := by rw [sSup_eq_iSup]; simp

@[simp]
theorem price_mul_atom (x : Probe D L) (a) :
    (x * atom a).price = x.eval a := by
  induction x using induction with
  | atom => rw [atom_mul_atom, price_atom, eval_atom]
  | iSup _ ih => simp [ih]

/-- Behavioral order: a robust bound is precisely a price bound valid after
adding any background (including backgrounds that are themselves probes). -/
theorem le_iff_price {x y : Probe D L} :
    x ≤ y ↔ ∀ z, (x * z).price ≤ (y * z).price :=
  ⟨fun _ _ => by gcongr, fun h a => by simpa using h (atom a)⟩

theorem ext_price {x y : Probe D L}
    (h : ∀ z, (x * z).price = (y * z).price) : x = y :=
  ext fun a => by simpa using h (atom a)

@[simp]
theorem pull_one (f : L → M) : pull (D := D) f 1 = 1 := by
  rw [← atom_one, pull_atom, D.pull_one, atom_one]

@[simp]
theorem pull_mul (f : L → M) (x y : Probe D M) :
    pull f (x * y) = pull f x * pull f y := by
  induction x using induction with
  | iSup _ ih => simp [ih]
  | atom =>
  induction y using induction with
  | iSup _ ih => simp [ih]
  | atom => simp_rw [atom_mul_atom, pull_atom, atom_mul_atom, D.pull_mul]

theorem price_push_mul (f : L → M) (x : Probe D L) (y : Probe D M) :
    (push f x * y).price = (x * pull f y).price := by
  induction y using induction with
  | atom => rw [price_mul_atom, eval_push, pull_atom, price_mul_atom]
  | iSup _ ih => simp [ih]

theorem projection (f : L → M) (x : Probe D L) (y : Probe D M) :
    push f (x * pull f y) = push f x * y := by
  apply ext_price
  intro z
  rw [price_push_mul, mul_assoc, mul_assoc, price_push_mul, pull_mul]

theorem projection' (f : L → M) (x : Probe D L) (y : Probe D M) :
    push f (pull f y * x) = y * push f x := by
  rw [mul_comm, projection, mul_comm]

theorem price_empty [IsEmpty L] (x : Probe D L) : x.price = ⊥ := by
  induction x using induction with
  | atom => rw [price_atom, D.price_empty]
  | iSup _ ih => simp [ih]

instance [IsEmpty L] : Subsingleton (Probe D L) where
  allEq _ _ := ext_price fun _ => by simp [price_empty]

/-! ### Scalars -/

theorem add_iSup (a : EReal) (b : ι → EReal) : a + ⨆ i, b i = ⨆ i, a + b i := by
  refine le_antisymm (EReal.add_le_of_forall_lt fun a' ha b' hb => ?_) (iSup_le fun i => ?_)
  · obtain ⟨i, hi⟩ := lt_iSup_iff.mp hb
    exact le_iSup_of_le i (add_le_add ha.le hi.le)
  · exact add_le_add le_rfl (le_iSup b i)

theorem iSup_add (a : ι → EReal) (b : EReal) : (⨆ i, a i) + b = ⨆ i, a i + b := by
  rw [add_comm, add_iSup]; exact iSup_congr fun _ => add_comm ..

@[simp]
theorem price_unit_one : (1 : Probe D Unit).price = 0 := by
  rw [← atom_one, price_atom, D.price_unit_one]

theorem price_unit_mul (x y : Probe D Unit) : (x * y).price = x.price + y.price := by
  induction x using induction with
  | iSup _ ih => simp [ih, iSup_add]
  | atom =>
  induction y using induction with
  | iSup _ ih => simp [ih, add_iSup]
  | atom => simp_rw [atom_mul_atom, price_atom, D.price_unit_mul]

theorem le_iff_unit {x y : Probe D Unit} : x ≤ y ↔ x.price ≤ y.price := by
  refine ⟨price_mono, fun h => le_iff_price.mpr fun z => ?_⟩
  rw [price_unit_mul, price_unit_mul]
  gcongr

theorem ext_unit {x y : Probe D Unit} (h : x.price = y.price) : x = y :=
  le_antisymm (le_iff_unit.mpr h.le) (le_iff_unit.mpr h.ge)

theorem exists_unit_price (c : EReal) : ∃ x : Probe D Unit, x.price = c := by
  induction c with
  | bot => exact ⟨_, price_bot⟩
  | coe c =>
    obtain ⟨a, ha⟩ := D.price_real c
    exact ⟨_, (price_atom a).trans ha⟩
  | top =>
    refine ⟨⊤, ?_⟩
    by_contra h
    obtain ⟨c, hc, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
    obtain ⟨a, ha⟩ := D.price_real c
    exact hc.not_ge ((ha.symm.trans (price_atom a).symm).le.trans (price_mono le_top))

/-- The constant probe (price `c` in the absence of label summation). -/
def scalar (c : EReal) : Probe D L :=
  pull (fun _ => ()) (exists_unit_price c).choose

theorem price_mul_scalar (x : Probe D L) (c : EReal) :
    (x * scalar c).price = x.price + c := by
  rw [scalar, ← price_push_mul, price_unit_mul, price_push,
    (exists_unit_price c).choose_spec]

@[simp]
theorem price_unit_scalar (c : EReal) : (scalar c : Probe D Unit).price = c := by
  simpa using price_mul_scalar (1 : Probe D Unit) c

@[simp]
theorem scalar_unit_price (x : Probe D Unit) : scalar x.price = x :=
  ext_unit (price_unit_scalar _)

@[simp]
theorem pull_scalar (f : L → M) (c : EReal) :
    pull (D := D) f (scalar c) = scalar c :=
  (pull_comp f _ _).symm

theorem price_scalar_mul (c : EReal) (x : Probe D L) :
    (scalar c * x).price = c + x.price := by
  rw [mul_comm, price_mul_scalar, add_comm]

@[gcongr]
theorem scalar_mono {a b} (h : a ≤ b) : (scalar a : Probe D L) ≤ scalar b :=
  le_iff_price.mpr fun _ => by rw [price_scalar_mul, price_scalar_mul]; gcongr

theorem scalar_add (a b : EReal) : (scalar (a + b) : Probe D L) = scalar a * scalar b :=
  ext_price fun _ => by simp [mul_assoc, price_scalar_mul, add_assoc]

@[simp]
theorem scalar_zero : (scalar 0 : Probe D L) = 1 :=
  ext_price fun _ => by simp [price_scalar_mul]

@[simp]
theorem scalar_bot : (scalar ⊥ : Probe D L) = ⊥ :=
  ext_price fun _ => by simp [price_scalar_mul]

@[simp]
theorem scalar_iSup (c : ι → EReal) :
    (scalar (⨆ i, c i) : Probe D L) = ⨆ i, scalar (c i) :=
  ext_price fun _ => by simp [price_scalar_mul, iSup_add]

/-- Shift (charge) probe by a constant. A robust cost bound `c` for going
from `x` to `y` is written `y ≤ x.shift c`. -/
def shift (x : Probe D L) (c : EReal) : Probe D L := x * scalar c

theorem shift_eq (x : Probe D L) (c : EReal) : x.shift c = x * scalar c := by rfl

@[gcongr]
theorem shift_mono {x y : Probe D L} {a b} (h : x ≤ y) (h' : a ≤ b) :
    x.shift a ≤ y.shift b := by
  unfold shift; gcongr

@[simp]
theorem price_shift (x : Probe D L) (c) : (x.shift c).price = x.price + c :=
  price_mul_scalar x c

theorem mul_shift (x y : Probe D L) (c) : x * y.shift c = (x * y).shift c :=
  (mul_assoc ..).symm

theorem shift_mul (x y : Probe D L) (c) : x.shift c * y = (x * y).shift c :=
  mul_right_comm ..

@[simp]
theorem eval_shift (x : Probe D L) (c) (a) : (x.shift c).eval a = x.eval a + c := by
  rw [← price_mul_atom, shift_mul, price_shift, price_mul_atom]

@[simp]
theorem shift_zero (x : Probe D L) : x.shift 0 = x := by simp [shift]

@[simp]
theorem shift_shift (x : Probe D L) (a b) :
    (x.shift a).shift b = x.shift (a + b) := by
  simp [shift, scalar_add, mul_assoc]

@[simp]
theorem pull_shift (f : L → M) (x : Probe D M) (c) :
    pull f (x.shift c) = (pull f x).shift c := by simp [shift]

@[simp]
theorem push_shift (f : L → M) (x : Probe D L) (c) :
    push f (x.shift c) = (push f x).shift c :=
  ext fun _ => by simp [eval_push]

@[simp]
theorem iSup_shift (x : ι → Probe D L) (c) :
    shift (⨆ i, x i) c = ⨆ i, (x i).shift c := by simp [shift]

@[simp]
theorem shift_iSup (x : Probe D L) (c : ι → EReal) :
    x.shift (⨆ i, c i) = ⨆ i, x.shift (c i) := by simp [shift]

theorem le_shift (x : Probe D L) {c} (hc : 0 ≤ c) : x ≤ x.shift c :=
  (shift_zero x).symm.le.trans (shift_mono le_rfl hc)

theorem le_shift_trans {x y z : Probe D L} {a b}
    (h : x ≤ y.shift a) (h' : y ≤ z.shift b) : x ≤ z.shift (a + b) := calc
  x ≤ y.shift a := h
  _ ≤ (z.shift b).shift a := shift_mono h' le_rfl
  _ = z.shift (a + b) := by rw [shift_shift, add_comm]

theorem le_shift_mul {x x' y y' : Probe D L} {a b}
    (h : x ≤ x'.shift a) (h' : y ≤ y'.shift b) : x * y ≤ (x' * y').shift (a + b) := calc
  x * y ≤ x'.shift a * y'.shift b := by gcongr
  _ = _ := by rw [mul_shift, shift_mul, shift_shift]

theorem le_add_eps {a b : EReal} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε) : a ≤ b := by
  rw [← add_zero b]
  refine EReal.le_add_of_forall_gt (by simp) (by simp) ?_
  intro b' hb e he
  obtain ⟨ε, hε, he'⟩ := EReal.exists_between_coe_real he
  exact (h ε (by simpa using hε)).trans (add_le_add hb.le he'.le)

theorem le_of_le_shift {x y : Probe D L}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y.shift ε) : x ≤ y :=
  fun a => le_add_eps fun ε hε => by simpa using eval_mono (h ε hε) a

theorem shift_le_iff {x y : Probe D L} (r : ℝ) :
    x.shift r ≤ y ↔ x ≤ y.shift (-r) := by
  rw [le_iff, le_iff]
  refine forall_congr' fun a => ?_
  rw [eval_shift, eval_shift, ← sub_eq_add_neg, EReal.le_sub_iff_add_le (by simp) (by simp)]

/-! ### Label manipulations -/

theorem pull_push_of_injective {f : L → M} (hf : Function.Injective f)
    (x : Probe D L) : pull f (push f x) = x := by
  have : Cartesian id id f f := {
    comm _ := rfl
    lift i j h := ⟨i, ⟨rfl, hf h⟩, fun _ => And.left⟩
  }
  rw [base_change this, pull_id, push_id]

theorem push_equiv (e : L ≃ M) (x : Probe D L) :
    push e x = pull e.symm x := by
  calc
    _ = pull e.symm (pull e (push e x)) := by rw [← pull_comp]; simp
    _ = _ := by rw [pull_push_of_injective e.injective]

theorem price_pull_equiv (e : L ≃ M) (x : Probe D M) : (pull e x).price = x.price := by
  simpa only [push_equiv, Equiv.symm_symm] using price_push e.symm x

theorem push_unit (x : Probe D L) :
    push (fun _ => ()) x = scalar x.price :=
  ext_unit (by simp)

/-- Entry price. -/
def point (x : Probe D L) (l : L) : EReal :=
  (pull (fun _ : Unit => l) x).price

theorem point_eq (x : Probe D L) (l : L) :
    x.point l = (pull (fun _ : Unit => l) x).price := by rfl

@[simp] theorem point_one (l : L) : (1 : Probe D L).point l = 0 := by simp [point]

@[simp]
theorem point_mul (x y : Probe D L) (l : L) :
    (x * y).point l = x.point l + y.point l := by simp [point, price_unit_mul]

@[simp]
theorem point_pull (f : L → M) (x : Probe D M) (l : L) :
    (pull f x).point l = x.point (f l) :=
  congrArg price (pull_comp (fun _ : Unit => l) f x).symm

@[simp]
theorem point_scalar (c : EReal) (l : L) : (scalar c : Probe D L).point l = c := by
  simp [point]

@[simp]
theorem point_shift (x : Probe D L) (c) (l) :
    (x.shift c).point l = x.point l + c := by simp [point]

@[simp]
theorem point_iSup (x : ι → Probe D L) (l) :
    point (⨆ i, x i) l = ⨆ i, (x i).point l := by simp [point]

@[gcongr]
theorem point_mono {x y : Probe D L} (h : x ≤ y) (l) : x.point l ≤ y.point l :=
  price_mono (pull_mono _ h)

theorem pull_const (x : Probe D L) (l) : pull (fun _ : M => l) x = scalar (x.point l) := by
  let f : M → Unit := fun _ => ()
  let g : Unit → L := fun _ => l
  change pull (g ∘ f) x = scalar (pull g x).price
  rw [pull_comp, ← scalar_unit_price (pull g x), pull_scalar, price_unit_scalar]

theorem push_fst_pull_snd (y : Probe D M) :
    push Prod.fst (pull Prod.snd y) = (scalar y.price : Probe D L) := by
  have h : Cartesian (@Prod.snd L M) Prod.fst (fun _ => ()) (fun _ => ()) := {
    comm _ := rfl
    lift m l _ := ⟨(l, m), ⟨rfl, rfl⟩, fun _ hp => Prod.ext hp.2 hp.1⟩
  }
  rw [← base_change h, push_unit, pull_scalar]

theorem push_snd_pull_fst (x : Probe D L) :
    push Prod.snd (pull Prod.fst x) = (scalar x.price : Probe D M) := by
  have h : Cartesian (@Prod.fst L M) Prod.snd (fun _ => ()) (fun _ => ()) := {
    comm _ := rfl
    lift l m _ := ⟨(l, m), ⟨rfl, rfl⟩, fun _ hp => Prod.ext hp.1 hp.2⟩
  }
  rw [← base_change h, push_unit, pull_scalar]

theorem push_fst_prod (x : Probe D L) (y : Probe D M) :
    push Prod.fst (pull Prod.fst x * pull Prod.snd y) = x.shift y.price := by
  rw [projection', push_fst_pull_snd, shift_eq]

theorem price_prod (x : Probe D L) (y : Probe D M) :
    (pull Prod.fst x * pull Prod.snd y).price = x.price + y.price := by
  rw [← price_push Prod.fst, push_fst_prod, price_shift]

end Probe

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
