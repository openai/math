module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Conduit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Sail

/-!
# Ticket desk core entry and label repricing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

namespace Office
open Patchwork
variable {o : Office d}

variable {s : ℕ}

variable (o) (j : d.c.space p s)
variable {U V : (B.prime p).L}

open Sail

abbrev unwound (m : o.Auto) (u : Mor U (Harp.port p o.A)) (v : Mor (Harp.port p o.A) V)
    (x y : o.Label s) :=
  o.conduit p s m u v x y

abbrev patching (m : o.Auto) (u : Mor U (Harp.port p o.A)) (v : Mor (Harp.port p o.A) V)
    (x y : o.Word s) :=
  u ≫ₐ (B.prime p).atL.map (o.circuit m s (x,y)) ≫ₐ v

lemma hull (m : o.Auto) (u : Mor U (Harp.port p o.A)) (v : Mor (Harp.port p o.A) V)
    (Uok : Bundle.BoundedSlopes U) (Vok : Bundle.BoundedSlopes V)
    {H : ℝ} (hH : 0 ≤ H) (b t : Probe (D j).data (o.Word s)) :
    (wave (D j) H (o.unwound m u v) (b.pull (o.jack s)) (t.pull (o.jack s))).price =
      (wave (D j) H (o.patching m u v) b t).price := by
  have e : o.unwound m u v = fun x y => o.patching m u v (o.jack s x) (o.jack s y) :=
    funext fun x => funext fun y => o.entry _ _ m u v x y
  rw [e]
  exact labels (D j) Uok Vok hH _ (o.jack s) (o.jack s) b t

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
