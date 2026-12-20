module
public import OAI.NumberTheory.EllipticRank.FQ.IndexLaw
public import OAI.NumberTheory.EllipticRank.Flux.Pool
public import OAI.NumberTheory.EllipticRank.HX.Biprod
public import OAI.NumberTheory.EllipticRank.ScaleEj
public import OAI.NumberTheory.EllipticRank.Scale

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq

/-- Growth bound and length precision of compiled HX. -/
abbrev compileScale := EjS 5
/-- Precision for testing ready gates. -/
abbrev activateScale := EjS 8
/-- Optimization precision; requested monotonicity precision on synchronized cuts. -/
abbrev feeScale := EjS 10
/-- Growth bound for rates and test tube arities; safety budget growth bound. -/
abbrev payScale := EjS 14
/-- Precision for synchronization (height, guard spills). -/
abbrev synchScale := EjS 17
/-- Growth bound for test count. -/
abbrev menuScale := SlackS 550000000
/-- Index set for the total stock where we request an interval. -/
abbrev Big := HFin (EjN 12)

/-- Regime used in Quiver, Flux, MIX. -/
class Regime (z : FQ.Input) : Prop where
  high : EjS 50 ≤ z.G
  discount : Ej 15 ≤ z.l
  lip_bound : (EjS 16).Mod z.L
  roll : hcard z.Ω = EjN 30
  age : (SlackN 680000000 : ℝˢ) ≼ z.A

/-- Governing width. -/
abbrev RollWidth := Ejbits 30

instance big_small [Regime z] : z.G.Small Big :=
  Scale.small_hFin (by trop [Regime.high (z := z)])

variable {m : Mill z}

/-- Height-zero carrier. -/
def Bare (V : m.C.Obj) : Prop :=
  m.ht V.num = 0 ∧ m.ht V.den = 0

/-- Zero cost on graph. -/
def Clean {X Y : m.C.Obj} (f : X ⟶ₕ Y) : Prop :=
  m.ht f.graph.zone = 0

/-- Admits PP recipe. -/
def Pigment (r : Pool z) {B : z.Reg} (U : m.C.Zone B) : Prop :=
  ∃ d : r.Paint B, d.read m = U

/-- Numerator and denominator admit PP recipes. -/
def Plain (r : Pool z) (X : m.C.Obj) : Prop :=
  Pigment r X.num ∧ Pigment r X.den

/-- Zone height of a cut. -/
def charge (m : Mill z) {V : m.C.Obj} (U : V.Sub) : z.G.R :=
  m.ht U.zone

@[legal] theorem legal_charge : Legal (@charge z m) := by unfold charge; legal

section
variable {V Z : m.C.Obj} {K I : NSA.Obj.{0}} [z.G.Small K] [z.G.Small I]

/-- Tube powered (switching indices). -/
def tubePow (t : Z ⟶ₕ V.pow K) : Z.pow I ⟶ₕ (V.pow I).pow K :=
  (V.powSwap K I).hom.comp (t.pow I)

/-- Pull back through a tube after duplication. -/
def probe (t : Z ⟶ₕ V.pow K) (Y : (V.pow I).Sub) : (Z.pow I).Sub :=
  (tubePow t).preimage (Y.pow K)

@[legal] theorem legal_tubePow : Legal (@tubePow z m) := by unfold tubePow; legal
@[legal] theorem legal_probe : Legal (@probe z m) := by unfold probe; legal

/-- Fee paid on a cut.
Sign convention: larger is worse; we seek an interval with small fee *gain*.
`rate` times dimension subtracted from charge of pullback at zero minus that at Y. -/
def fee (t : Z ⟶ₕ V.pow K) (rate : z.G.R) (Y : (V.pow I).Sub) : z.G.R :=
  charge m (probe (I := I) t ⊥) - charge m (probe t Y) - rate * Y.dim

@[legal] theorem legal_fee : Legal (@fee z m) := by unfold fee; legal

end

/-- Stock object, guards and full set of tests (jobs will use menus, i.e., words in tests). -/
structure Request (m : Mill z) where
  V : m.C.Obj
  guards : NSA.Obj.{0}
  guardMap : guards → (V ⟶ₕ V)
  K : NSA.Obj.{0}
  [small : z.G.Small K]
  tests : NSA.Obj.{0}
  src : tests → m.C.Obj
  tube : ∀ j, src j ⟶ₕ V.pow K
  rate : tests → z.G.R
  target : tests → z.G.R

attribute [instance] Request.small

/-- Defect of stability: leak of image relative to original. -/
def spill {V : m.C.Obj} (f : V ⟶ₕ V) (Y : V.Sub) : z.G.R := (f.image Y).leak Y

@[legal] theorem legal_spill : Legal (@spill z m) := by unfold spill; legal

namespace Request

variable (a : Request m) {I : NSA.Obj.{0}} [z.G.Small I]

/-- Price for a test. -/
abbrev price (j : a.tests) (Y : (a.V.pow I).Sub) : z.G.R := fee (a.tube j) (a.rate j) Y

/-- Synchronized: negligible height and guard spills. -/
def Sync (Y : (a.V.pow I).Sub) : Prop :=
  synchScale.Tiny (charge m Y).val ∧
  ∀ j : a.guards, synchScale.Tiny (spill ((a.guardMap j).pow I) Y).val

/-- Operators compiled by Flux. -/
def Good (f : a.V ⟶ₕ a.V) : Prop :=
  Clean f ∧
  (∀ i, f.comp (a.guardMap i) = (a.guardMap i).comp f) ∧
  ∃ g : ∀ j, a.src j ⟶ₕ a.src j, Legal g ∧ ∀ j,
    Clean (g j) ∧ (f.pow a.K).comp (a.tube j) = (a.tube j).comp (g j)

variable [Regime z]

/-- Large power where price caps and monotonicity requested; also room to stack. -/
abbrev total := a.V.pow Big

/-- Laws including price hypotheses on `total`, and PP presentations for use in Cash. -/
structure Valid (r : Pool z) : Prop where
  bareV : Bare a.V
  dim_mod : compileScale.Mod a.V.dim.val
  dim_visible : ¬ compileScale.Tiny a.V.dim.val
  guards_small : (EjS 18).Small a.guards
  columns_small : payScale.Small a.K
  tests_small : menuScale.Small a.tests
  exists_test : Nonempty a.tests
  legal_guard : Legal a.guardMap
  legal_src : Legal a.src
  legal_tube : Legal a.tube
  legal_rate : Legal a.rate
  legal_target : Legal a.target
  target_pos (j) : 0 < a.target j
  target_mod (j) : compileScale.Mod (a.target j).val
  target_visible (j) : ¬ compileScale.Tiny (a.target j).val
  rate_mod (j) : payScale.Mod (a.rate j).val
  epi (j) : (a.tube j).Surjective
  bare_src (j) : Bare (a.src j)
  price_top (j) :
    a.price (I := Big) j ⊤ ≤ (a.target j / 1000) * a.total.dim
  price_mono (j) {Y Y' : a.total.Sub} :
    a.Sync Y → a.Sync Y' → Y ≤ Y' →
    (a.price j Y).val ≤ₐ[feeScale.v] (a.price j Y').val
  plain_V : Plain r a.V
  -- num of src can be obtained as projection of tube graph
  plain_den : ∃ d : ∀ j, r.Paint (a.src j).wire,
    Legal d ∧ ∀ j, (d j).read m = (a.src j).den
  plain_guard : ∃ d : a.guards → r.Paint (a.V ×ₕ a.V).wire,
    Legal d ∧ ∀ i, (d i).read m = (a.guardMap i).graph.zone
  plain_tube : ∃ d : ∀ j, r.Paint (a.src j ×ₕ a.V.pow a.K).wire,
    Legal d ∧ ∀ j, (d j).read m = (a.tube j).graph.zone

end Request
end OAI.NumberTheory.EllipticRank.Flux
