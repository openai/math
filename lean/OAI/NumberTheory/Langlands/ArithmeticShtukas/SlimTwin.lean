module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Slender
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard

/-!
# Width narrowing on Twin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

namespace Hold

variable [Serre.Available.{0}] [Brew]
variable (s : Hold)

abbrev thin (v : Height) : Hold := {s with w := v}

abbrev Lines (X Y : s.N) := ∀ i, s.A.op.W.Mat (s.peek i X) (s.peek i Y)

/-- Loading through families as a single through-arrow. -/
def shipper {X Y} (f : s.Lines X Y) : s.B.op.W.Mat X Y :=
  s.B.W.mop (s.U.bmat s.P Y.unop X.unop (fun i => s.A.W.munop (f i)))

variable {v : Height}

omit [Wires.ExtensionKit] in
lemma shipper_coeff {X Y} (f : s.Lines X Y) :
    s.B.op.W.coeff (s.shipper f) s.w =
      long (s.load X Y (fun i => s.A.op.W.coeff (f i) s.w)) := rfl

omit [Wires.ExtensionKit] in
lemma slim_load (le : v ≤ s.w) {X Y} (f : s.Lines X Y) :
    slim s.B.op le (s.load X Y (fun i => s.A.op.W.coeff (f i) s.w)) =
      (s.thin v).load X Y (fun i => s.A.op.W.coeff (f i) v) :=
  s.B.op.W.res_coeff le (s.shipper f)

lemma drops_ship (le : v ≤ s.w) (X) (p : s.Bag X) (r : (s.thin v).Bag X)
    (h : ∀ i, Drops s.A.op le (p i) (r i)) :
    Drops s.B.op le (s.ship X p) ((s.thin v).ship X r) := by
  unfold Drops
  erw [s.spread_ship, (s.thin v).spread_ship]
  let pp : s.U.RawCut s.P s.w X.unop := fun i => (s.A.op.spread s.w _ (p i)).unop
  let rr : s.U.RawCut s.P v X.unop := fun i => (s.A.op.spread v _ (r i)).unop
  change (s.B.W.up le X.unop).op.push (s.U.bsub _ _ _ pp).op ≤ (s.U.bsub _ _ _ rr).op
  rw [← Sb.op_pull, Sb.op_le_op, ← s.U.bedge_up, ← s.U.bsub_pull]
  apply s.U.bsub_mono_ae
  refine .of_forall fun i => ?_
  have k := Sb.unop_le_unop.mpr (h i)
  erw [Sb.unop_push] at k
  exact k

end Hold
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop} {x : Host l y}

namespace Twin

variable (r : t.Twin s x) (w : Height)

lemma slender : r.fleet.Slender where
  rise {w _} le _ _ f := (r.hold w).slim_load le f
  ship {w _} le X p r' := (r.hold w).drops_ship le X p r'

end Twin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
