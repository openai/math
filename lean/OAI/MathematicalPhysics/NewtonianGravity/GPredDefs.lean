module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateBasic
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Local

/-!
# Prediction on normalized analytic germs

This is the version of the small-rate calculus used for the analytic
computations in §§CF–CI. Discrete operands (e.g., programmable data,
pointer and current memory) fit in the input word of the context; continuous
operands in normalized coordinates are tested over the domain filter of the
germs.

* `GPred` means approximation at one precision and rate. Test at exact
  NC-computable arguments. As in `NC.PredictExact`, quantification over
  contexts lets us apply this to rounded arguments in another algorithm.
* `GCheap` is the form convenient for closure properties. We require
  `GPred` for arbitrary *fixed* precision and arbitrary small positive
  *fixed* rate, eventually as late parameters are chosen. Also require
  fiber-wise analytic bounds with one power uniform through late parameters.
  (These bounds control the effect of rounding.)

For analytic bounds we work locally about each fixed center. For prediction
we need compact-local uniformity: in any single test requiring one algorithm,
the evaluation arguments must `Lands` in S. This implies the joint local
condition and yields enough compactness to work with local algorithms.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter

/-- Context extension with definitional equality of the size parameters. -/
structure Extension {ι : Type} (C : Ctx ι) where
  β : Type
  i : β → ι
  l : Filter β
  op : β → ℕ
  small : IsPoly l (fun a => C.n (i a)) (fun a => (op a).size)
  tends : Tendsto i l C.l
  inp : Runs .nc ⟨fun a => C.n (i a), l, op, small⟩ (fun a => C.inp (i a))

abbrev Extension.T {ι : Type} {C : Ctx ι} (e : Extension C) : Ctx e.β :=
  ⟨fun a => C.n (e.i a), e.l, e.op, e.small⟩

theorem Extension.ext {ι : Type} {C : Ctx ι} (e : Extension C) : Ext C e.T e.i :=
  ⟨fun _ => rfl, e.tends, e.inp⟩

end OAI.MathematicalPhysics.NewtonianGravity.NC

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter NC

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

/-- Test for prediction on a germ: at an exact NC argument in an extension. -/
structure GermTrial {ι : Type} (C : Ctx ι) (S : Set E) extends Extension C where
  x : β → E
  lands : Lands x l S
  arg : RunsR .nc toExtension.T x

/-- Prediction at a fixed rate and precision. -/
def GPred {ι : Type} (C : Ctx ι) (r p : ℝ) {S : Set E} (f : LGerm C.l S F) : Prop :=
  ∀ t : GermTrial C S, Approx (.rate r) t.T p (fun b => f.rep (t.i b) (t.x b))

/-- Outer filter of late parameters (with a mild assumption for diagonalization,
as in `NC.Late`). -/
structure Outer (κ : Type) where
  l : Filter κ
  diag : ∃ g : κ → ℕ, Tendsto g l atTop

variable {κ : Type} (o : Outer κ) {ι : κ → Type} (C : ∀ k, Ctx (ι k))

@[nc_pred] def Outer.Big : Prop :=
  ∀ᶠ k in o.l, Tendsto (C k).n (C k).l atTop

@[nc_pred] def GCModerate {S : κ → Set E} (f : ∀ k, LGerm (C k).l (S k) F) : Prop :=
  ∃ d : ℝ, ∀ᶠ k in o.l, GEst (fun i => (2 ^ (C k).n i : ℝ) ^ d) (f k)

/-- Prediction while late parameters vary. -/
@[nc_pred] structure GCheap {S : κ → Set E} (f : ∀ k, LGerm (C k).l (S k) F) : Prop where
  moderate : GCModerate o C f
  pred : ∀ r : ℝ, 0 < r → ∀ p : ℝ, ∀ᶠ k in o.l, GPred (C k) r p (f k)

/-- Discrete computation while late parameters vary. -/
@[nc_pred 0 2] def Outer.Free {A : Type} [Encode A] (w : ∀ k, ι k → A) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ k in o.l, Runs (.rate r) (C k) (w k)

/-- Test instance across the late parameters. -/
structure Outer.Valid {β : Type} (T : Late κ β) (j : β → (Σ k, ι k)) : Prop where
  outer : T.outer ≤ o.l
  rate : T.rate = 1
  index : ∀ᶠ k in T.outer, Tendsto j (T.fiber k) ((C k).l.map (Sigma.mk k))
  size : ∀ᶠ b in T.l, (C (j b).1).n (j b).2 = T.n b
  inp : NC.Free T (fun b => (C (j b).1).inp (j b).2)

/-- Test instance including an evaluation argument in the germ domain. -/
structure GCValid (S : κ → Set E)
    {β : Type} (T : Late κ β) (j : β → (Σ k, ι k)) (x : β → E) : Prop
    extends Outer.Valid o C T j where
  lands : ∀ᶠ k in T.outer, Lands x (T.fiber k) (S k)
  cheap : Cheap T x

namespace Outer

@[nc_pred 0 2] def Short (x : ∀ k, ι k → ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ k in o.l, ∀ᶠ i in (C k).l, (x k i : ℝ) ≤ (2 ^ (C k).n i : ℝ) ^ r

@[nc_pred 0 2] def Moderate {E : Type} [Norm E] (x : ∀ k, ι k → E) : Prop :=
  ∃ d : ℝ, ∀ᶠ k in o.l, ∀ᶠ i in (C k).l, ‖x k i‖ ≤ (2 ^ (C k).n i : ℝ) ^ d

/-- Continuous version of `Outer.Free`. -/
@[nc_pred 0 2] structure Cheap (x : ∀ k, ι k → E) : Prop where
  moderate : o.Moderate C x
  approx : ∀ r : ℝ, 0 < r → ∀ p : ℝ, ∀ᶠ k in o.l, Approx (.rate r) (C k) p (x k)

/-- Context change allowing tiny rates and eventual conditions at both filters. -/
@[nc_pred 0 2] structure Ext {δ : κ → Type} (D : ∀ k, Ctx (δ k)) (p : ∀ k, δ k → ι k) :
    Prop where
  tendsto : ∀ᶠ k in o.l, Tendsto (p k) (D k).l (C k).l
  size : ∀ᶠ k in o.l, ∀ᶠ i in (D k).l, (C k).n (p k i) = (D k).n i
  inp : o.Free D (fun k i => (C k).inp (p k i))

end Outer

end OAI.MathematicalPhysics.NewtonianGravity.Three

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.Ctx

variable {α : Type}

/-- Context with widened filter and an extra (clipped) address operand. -/
def widen (C : Ctx α) (J : α → Type) (addr : ∀ i, J i → ℕ) : Ctx (Σ i, J i) :=
  (C.pull Sigma.fst).more (fun z => min (addr z.1 z.2) (2 ^ ((C.n z.1) ^ 2)))
    (((IsPoly.self.pow 2).add (IsPoly.const 1)).mono <|
      Filter.Eventually.of_forall fun _ =>
        (Nat.size_le_size (min_le_right ..)).trans Nat.size_pow.le)

end OAI.MathematicalPhysics.NewtonianGravity.NC.Ctx
