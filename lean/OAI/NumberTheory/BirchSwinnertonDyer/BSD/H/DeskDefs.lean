module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CapPrice


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

/-! ## Lexicographic limits -/

namespace Scales

/-- Scale filter, also used on a single fresh ray. -/
def high : Ultrafilter ℝ≥0 := Ultrafilter.of atTop

lemma high_le : (high : Filter ℝ≥0) ≤ atTop := Ultrafilter.of_le _

/-- Fubini ultrafilter, first `b` slots, slot 0 innermost
(i.e. fastest-growing). Slots ≥ `b` are zero. -/
def part : ℕ → Ultrafilter Scales
  | 0 => pure 0
  | b+1 => high.bind fun t => (part b).map fun s => s + Pi.single b t

/-- Ordered-scale filter; used outside the temperature filter. -/
def lex : Ultrafilter Scales := (Ultrafilter.of atTop).bind part

end Scales

/-! ## Through-costs, entropy and readiness -/
namespace Stock
variable (X : Stock F A)

/-- Increment when adjoining the indicated observations of the symbol.
Fixed sizes, fixed positions; this gives the same result as stripping
through the stock scales with the additions fixed.
`none` = global; `some u` = local average `u`. -/
def through (c : Channel F) (W : Config F A) : ℝ :=
  limUnder Scales.lex fun s =>
    price c (X.state.eval s + Config.pull X.sym W) - price c (X.state.eval s)

/-- Rate in any direction; using full displacement rather than unit vectors. -/
def entropy (d : Base) : ℝ := X.through none {Obs.record d.place id}

/-- Through-tariff: see `through`, `Obs.tariff`. -/
def tariff (o : Obs F A) (W : Config F A) (k : Scheme F o.1.A) : ℝ :=
  (X.through none (o.change k ::ₘ W) - X.through none (o ::ₘ W)) / o.2.size

def chargeObs (o : Obs F A) (W : Config F A) : ℝ :=
  if o.2.size = 0 then 0 else o.1.kind.charge (X.tariff o W)

/-- Bill for the new observations (not including the deficit gain). -/
def bill (W : Config F A) : ℝ :=
  markSum W X.chargeObs

/-- The symbol is actually held at a receding copy in this direction.
This supplies spectral estimates on the open wrong side. -/
def Witness (P : Page) (d : Plane) : Prop :=
  ∃ i, ∀ s : Scales,
    (X.state.eval s).Holds (P.place ((s i : ℝ) • d)) X.sym

/-- Base witness. -/
abbrev Also (v : Base) : Prop :=
  X.Witness default (Base.plane v)

structure Ready (e : Axis) : Prop where
  behind : X.Also (-e.val)
  free_shift (c : Channel F) (W : Config F A) {t : ℝ} (ht : 0 ≤ t) :
    X.through c (Obs.record (Base.place (t • e.val)) id ::ₘ W.shift (t • e.val)) =
      X.through c W + t * X.entropy e.val

/-! ## Continuations -/

/-- Extension at any fresh displacement (including 0), with delay allowed,
with a side holding in the same transverse direction (`2D+ae` relative
to the source). In particular no side holding needed in an axial step. -/
def Step (e : Axis) (Y : Stock F A) : Prop :=
  ∃ (k : ℕ) (p : Y.Label → X.Label)
    (d : Coeff Base) (a : Coeff ℝ),
    Function.Surjective p ∧ Y.sym = X.sym ∘ p ∧
    d.Supp (Set.Ici (k + X.bound)) ∧ a.Supp (Set.Ici (k + X.bound)) ∧
    ∀ s : Scales,
      ((X.state.eval (fun i => s (k + i))).pull p).shift (-d.eval s) ≤ Y.state.eval s ∧
      (Y.state.eval s).Holds (Base.place (d.eval s + a.eval s • e.val)) Y.sym

/-- Continuation of stock `X` to stock `Y`, along axis `e`.
The step property allows spectral conditions of vanishing or branch
divisibility on any cell with bounded horizontal range to pass to `Y`.
The entropy property gives a bound on every signal; in particular,
pre-existing free displacements pass to `Y`. -/
structure Continues (e : Axis) (Y : Stock F A) : Prop where
  steps : Relation.ReflTransGen (fun X Y : Stock F A => X.Step e Y) X Y
  le {B : Type} (f : A → B) (d : Base) :
    (Y.map f).entropy d ≤ (X.map f).entropy d

end Stock

/-! ## Potential -/
def PState.gap [Finite Λ] (S : PState F Λ) (u : Submean F) : ℝ :=
  limUnder Scales.lex fun s => deficit u (S.eval s)

namespace DynObs

def eval (o : DynObs F Λ) (s : Scales) : Obs F Λ := (o.1, o.2.eval s)

variable [Finite Λ] (o : DynObs F Λ) (S : PState F Λ)

def tariff (k : Scheme F o.1.A) : ℝ :=
  limUnder Scales.lex fun s => (o.eval s).tariff (S.eval s) k

open Classical in
def charge : ℝ :=
  if o.2.size = 0 then 0 else o.1.kind.charge (o.tariff S)

end DynObs

namespace PState
variable [Finite Λ] (S : PState F Λ)

def charge : ℝ := markSum S DynObs.charge

/-- Potential in the pressure game, with arithmetic caps of `Cap`. -/
def potential : ℝ :=
  S.charge - ∑' v, wf v * S.gap (.full v)

end PState

/-! ## Height -/

namespace HeightGame

structure Box (F : Type) [Field F] [NumberField F] [Places F] where
  A : Type
  X : Stock F A

structure Inputs (F : Type) [Field F] [NumberField F] [Places F] (Λ I : Type) where
  box : I → Box F
  lab : ∀ i, Λ → (box i).X.Label
  bij : Function.Bijective (fun l i => lab i l)

namespace Inputs
variable (u : Inputs F Λ I)

/-- Tuple of input symbols -/
def tuple (l : Λ) (i : I) : (u.box i).A :=
  (u.box i).X.sym (u.lab i l)

/-- Determined by the input symbols -/
def Sees (f : Λ → A) : Prop := ∀ l l', u.tuple l = u.tuple l' → f l = f l'

variable (del : I → ℕ) (d : I → Coeff Base) (S : PState F Λ)

def batch [Fintype I] : PState F Λ :=
  (∑ i, (((u.box i).X.state.delay (del i)).shift (d i)).pull (u.lab i)) + S

/-- Valid recipe: there is a cut `b` up to which the inputs are independent,
and all translations and new observations use only later slots.
All symbols are determined by input *port* symbols. -/
structure Valid (b : ℕ) : Prop where
  ends (i : I) : del i + (u.box i).X.bound ≤ b
  shift (i : I) : (d i).Supp (Set.Ici b)
  supp : S.Supp (Set.Ici b)
  seen : ∀ o ∈ S, u.Sees o.1.sym

end Inputs

structure Feasible (f : Box F → ℝ) : Prop where
  nonneg : 0 ≤ f
  bound {Λ I : Type} [Finite Λ] [Nonempty Λ] [Fintype I] (u : Inputs F Λ I)
    {del : I → ℕ} {d : I → Coeff Base} {S : PState F Λ} {b : ℕ} (h : u.Valid del d S b) :
    ∑ i, f (u.box i) ≤ (u.batch del d S).potential

/-- Our fixed choice of a maximal feasible discount. -/
def discount : Box F → ℝ := Classical.epsilon (Maximal Feasible)

end HeightGame

/-- Height of the stock in our common pricing system. -/
def Stock.height (X : Stock F A) : ℝ :=
  X.state.potential - HeightGame.discount ⟨_, X⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
