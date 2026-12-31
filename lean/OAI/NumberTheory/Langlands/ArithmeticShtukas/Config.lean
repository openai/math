module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Arrangement
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.LField.Closure
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Algebra.Algebra.Hom.Rat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
# Global parameters

Fixed parameters for the determinant construction of Paper 5, shared between
all levels and stages used in the proof. For example, a good donor at subtotal
`S` (containing `g.S₀`) is any donor whose prime is not in `S`. Any donor used
for analytic tests may only need to satisfy `p ∉ g.S₀`, even on the bigger
level.

No cusp vector (nor Satake data) built in: this allows the same parameters to
serve for both slots of detection. Also independent of the curve.

See also the `Config.Data` constructor API (holds the varying parameters at
fixed `n, b, F`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

/-- No auxiliary panels; see simplification of P5 markers. -/
abbrev panel : _root_.OAI.NumberTheory.Langlands.LatticeModifications.PanelData := { m := 0, dim := Fin.elim0 }

instance (n : ℕ) (Leg : Type) : IsEmpty (panel.clock n Leg).Aux :=
  inferInstanceAs (IsEmpty (Fin 0))

abbrev Lists.clock {n : ℕ} {Emb : Type} (d : Lists n Emb) := panel.clock n d.Leg

/-- Uniform finite-prime conditions, cf. `pulse:level`. -/
structure PrimeOK (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (b : ℕ)
    (p : Nat.Primes) : Prop where
  large : 5 < p.val
  level : ¬ p.val ∣ b
  discF : ¬ (p.val : ℤ) ∣ NumberField.discr F
  discE : ¬ (p.val : ℤ) ∣ NumberField.discr E

/-- Fixed determinant parameters over `F` at rank `n` and level `b`. -/
structure Config.Data {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (n b : ℕ) where
  hn : 2 ≤ n
  hb : 0 < b
  E : GField
  incl : ClosureHom F E
  square : incl.comp ι = E.base
  d : Lists n (F →ₐ[ℚ] E)
  even : Even d.L
  S₀ : Finset Nat.Primes
  good : ∀ {p}, p ∉ S₀ → PrimeOK F E b p
  base : d.clock.Color
  short : d.Short d.clock base
  ratLen : d.clock.RatLen base

/-- Fixed determinant parameters over `F`. -/
structure Config (F : Type) [Field F] [NumberField F] where
  ι : ClosureHom ℚ F
  n : ℕ
  b : ℕ
  data : Config.Data ι n b

namespace Config

variable {F : Type} [Field F] [NumberField F]

/-- Bundle the parameters. -/
def Data.config {ι : ClosureHom ℚ F} {n b : ℕ} (d : Data ι n b) : Config F :=
  ⟨ι, n, b, d⟩

variable (g : Config F)

lemma hn : 2 ≤ g.n := g.data.hn
lemma hb : 0 < g.b := g.data.hb

instance : NeZero g.n := ⟨(lt_of_lt_of_le (by decide) g.hn).ne'⟩
instance : NeZero g.b := ⟨g.hb.ne'⟩

abbrev split := g.data.E
abbrev E : Type := g.split
abbrev Emb := F →ₐ[ℚ] g.E
abbrev incl : ClosureHom F g.E := g.data.incl

/-- The closure map specifying the embedding of the splitter. -/
abbrev i : ClosureHom ℚ g.E := g.split.base

lemma square : g.incl.comp g.ι = g.i := g.data.square

/-- Distinguished embedding for the equations. -/
def σ₀ : g.Emb := g.incl.base.toRatAlgHom

lemma emb_nonempty : Nonempty g.Emb := ⟨g.σ₀⟩

abbrev d : Lists g.n g.Emb := g.data.d
abbrev S₀ := g.data.S₀
abbrev clock := g.d.clock
abbrev base : g.clock.Color := g.data.base

lemma even : Even g.d.L := g.data.even
lemma good {p : Nat.Primes} : p ∉ g.S₀ → PrimeOK F g.E g.b p := g.data.good

lemma short : g.d.Short g.clock g.base := g.data.short
lemma ratLen : g.clock.RatLen g.base := g.data.ratLen

/-- Distinguished block. -/
def block : g.d.Block := (g.d.exists_block ⟨g.σ₀, true⟩).choose

lemma get_block : g.d.blocks.get g.block = ⟨g.σ₀, true⟩ :=
  (g.d.exists_block ⟨g.σ₀, true⟩).choose_spec

def pos (j : Fin g.n) : g.d.High := g.d.pos (g.block, j)

lemma highLetter_pos (j : Fin g.n) :
    g.d.highLetter (g.pos j) = ⟨g.σ₀, true⟩ := by
  rw [pos, g.d.highLetter_pos, g.get_block]

lemma N_pos : 0 < g.d.N := (g.pos 0).pos

end Config

/-- API statement for existence. -/
def ConfigsExist : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (n b : ℕ), 2 ≤ n → 0 < b →
    Nonempty (Config.Data ι n b)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
