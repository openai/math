module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.WireInk.Lees
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.InkThread
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Dial

/-!
# Passive wire: free cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open Filter LatticeModifications PIT Supply Cuisine Galley
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U}

namespace WireInk

variable {z : Bow x} {a b : Batch z.M.N} {X Y : x.Spool}

variable (θ : WireInk z a X)

theorem cuts (η : WireInk z b Y) (t : Tape z.M a b)
    {p : Sb (meal U z.v.lamp a)} {q : Sb (meal U z.v.lamp b)}
    (h : (mealMap U z.v.lamp t).push p ≤ q) :
    (θ.roll η t).push (θ.cut p) ≤ η.cut q := by
  erw [Mor.push_le_iff, cut, cut, ← Mor.seq_pull, roll, Mor.seq_assoc θ.iso.hom,
    Mor.seq_assoc _ η.iso.inv, IsoA.inv_hom, Mor.seq_aid, Mor.seq_pull θ.iso.hom]
  exact Mor.pull_mono _ (Mor.push_le_iff.mp h)

theorem roll_dialTape (f : Bench.Thread.Arr (tUnit x.Spool) (tUnit x.Spool)) :
    θ.roll θ (dialTape a f) = x.Ws.A.dial X (x.cast (tUnit _) (tUnit _) f) := by
  rw [← cast_dial]
  apply rolled
  exact .of_forall fun i => by
    erw [Tape.fire, fire_dialTape]
    exact (x.B i).A.dial_nat _ _

theorem free (p : Sb (meal U z.v.lamp a))
    (h : ∀ t : Tape z.M a a, (mealMap U z.v.lamp t).push p ≤ p) :
    x.Ws.ctrl.Supports ⊥ (θ.cut p) := by
  apply free_dial
  intro f
  rw [cast_dial, ← θ.roll_dialTape]
  exact θ.cuts _ _ (h _)

theorem free_recipe {s : PIT.Station I} {x : Brine K S s.U} {z : Bow x}
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {r : Recipe s.U z.v.lamp Z} {wide fee} (ok : r.Good s wide fee)
    {w a y m c} (hw : wide w) (ha : Swell z.M s w a y m c)
    {X : x.Spool} (θ : WireInk z a X) (u : Z) :
    x.Ws.ctrl.Supports ⊥ (θ.cut (r.k w a u)) :=
  θ.free _ fun t => ok.sends hw ha hw ha le_rfl (.of_forall fun _ => le_rfl) t u
