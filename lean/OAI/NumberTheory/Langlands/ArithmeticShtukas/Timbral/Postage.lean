module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Afloat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Post
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Axis

/-!
# From the raw post

Adapter for `Timbral.post`: the wide-coordinate match equations for
arrows and cuts are precisely the narrow ones at positive width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}

open Showroom

variable (t : Timbral m)
variable (v : t.Valid) (a : Band (chart p)) (c : Cabin) (z : a.Ends c.J)

lemma boat_ep_eq :
    (t.boat v a c z).ep = (t.post v a c z).wash.s := by
  unfold post
  rw [Theater.Back.sight_id]
  rfl

variable (w : Height)
variable {X Y : (t.actor a c).op.N}

lemma sp_eq_rise_iff {f : (t.actor a c).op.W.Mat X Y}
    (hf : (t.medium v a c w).ok f)
    (g : (t.boat v a c z).Fam X Y) :
    (t.boat v a c z).sp w f = (t.boat v a c z).rise w X Y g ↔
      (t.post v a c z).MatchesMat w f g := by
  unfold Sight.MatchesMat
  erw [← boat_ep_eq]
  let q := t.boat v a c z
  have h := q.rel w hf
  change _ ↔ q.ep.Rel w _ (long (q.rise w X Y g))
  exact ⟨fun e => by erw [← e]; exact h, fun e => h.unique e⟩

lemma wash_eq_ship_iff
    (p : Sb ((t.actor a c).op.W.aperture w X)) (p' : (t.boat v a c z).Bags w X) :
    (t.boat v a c z).wash w X p = (t.boat v a c z).ship w X p' ↔
      (t.post v a c z).wash.s.sp ((t.actor a c).op.spread w X p) =
        sendSub m.A c.V w X (fun i => m.A.op.spread w _ (p' i)) := by
  let q := t.boat v a c z
  erw [← boat_ep_eq]
  let e := q.e.spread w X
  exact (e.injective.eq_iff).symm.trans (iff_of_eq (congrArg₂ Eq
    (q.ep.spread_tintWash p) (((keel m c).hold w).spread_ship X p')))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
